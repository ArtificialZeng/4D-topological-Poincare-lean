import NativeProtectedFamilyTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeProtectedFamilyClearing
open NativeInteriorWorkingRegion
open ManifoldArcRealization.FiniteFamilyDiskClearing
open ActualProtectedFiniteFamilyClearing ActualCommonClearedWhitneyFamilyNext
open ActualInteriorPositionTransport ActualInteriorClearingPushforward
open ActualClearingNormalDataPushforward
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The full finite family uses one constructed V and one gV. No original
cross-disk hypothesis is inferred from single-disk general position. -/
theorem nativeProtectedFamilyClearingTarget_holds : nativeProtectedFamilyClearingTarget := by
  intro X _ _ _ _ HN Z _ _ _ _ _ I f hfinj hfint hfs hfi ι _ δ hδ E hE hEsub hs hint hregular
    hcross q hq hqE hqother hf Q hQ hfiniteQ hqQ havoid P hP
  letI := nativeInteriorAtlas X
  letI := nativeInteriorIsManifold X
  obtain ⟨V, _hSC, ⟨metric⟩, hcoherent, he, δV, fV, hsV, hfV, heq, hgerm, hrank, hfib⟩ :=
    commonNativeFamilyWorkingTarget_holds X Z f hfint ι δ hδ E hE hEsub hs hint
  letI := hcoherent
  let e : V → X := fun v => v.val.val
  have hinj : Injective e := native_working_inclusion_injective V
  have hecont : Continuous e := he.contMDiff.continuous
  have hfe : e ∘ fV = f := funext hfV
  have hfVs : ContMDiff I IFour ∞ fV := by
    apply native_working_map_smooth V fV
    rw [show (fun z => (fV z).val.val) = f by exact funext hfV]
    exact hfs
  have hfVi : ∀ x, IsDiffImmersionAt I IFour fV x := by
    intro x
    apply (IsDiffImmersionAt.comp_isLocalDiffeomorphAt_right_iff
      fV.continuous.continuousAt (he (fV x)) (by simp)).mpr
    change IsDiffImmersionAt I JFour (e ∘ fV) x
    rw [hfe]
    exact hfi x
  have hδVs (i : ι) (z : ℂ) (hzE : z ∉ E i) :
      MDifferentiableAt IPlane IFour (δV i) z :=
    ((hsV i z hzE).contMDiffAt ((hE i).isClosed.isOpen_compl.mem_nhds hzE)).mdifferentiableAt (by simp)
  have hpV (i : ι) : Position (I:=I) (J:=IFour) fV (δV i) (E i) (q i) :=
    injectivePositionTransportTarget_holds e f fV (δ i) (δV i) (E i) (q i)
      hinj he hfVs hfV hfinj (hgerm i) (fun z _ hzE => hδVs i z hzE) (hq i) (hqE i) (hf.position i)
  have hhit (i : ι) : interiorHits fV (δV i) = interiorHits f (δ i) := by
    ext z
    constructor
    · rintro ⟨hz, x, hx⟩
      exact ⟨hz, x, (hfV x).symm.trans ((congrArg e hx).trans
        (heq i (mem_closedBall_zero_iff.mpr hz.le)))⟩
    · rintro ⟨hz, x, hx⟩
      exact ⟨hz, x, hinj ((hfV x).trans (hx.trans
        (heq i (mem_closedBall_zero_iff.mpr hz.le)).symm))⟩
  have hdisk (i j : ι) (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
      δV i z ∈ δV j '' closedBall (0:ℂ) 1 ↔ δ i z ∈ δ j '' closedBall (0:ℂ) 1 := by
    constructor
    · rintro ⟨w, hw, hew⟩
      exact ⟨w, hw, (hfib j i w hw z hz).mp hew⟩
    · rintro ⟨w, hw, hew⟩
      exact ⟨w, hw, (hfib j i w hw z hz).mpr hew⟩
  have hother (i : ι) (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
      δV i z ∈ otherDisks (fun j => (δV j : ℂ → V)) i ↔ δ i z ∈ otherDisks δ i := by
    simp only [otherDisks, mem_iUnion]
    exact exists_congr (fun j => exists_congr (fun _ => hdisk i j z hz))
  have hfam : FamilyPosition (I:=I) (J:=IFour) fV (fun i => δV i) E q := by
    refine ⟨hpV, ?_⟩
    intro i z hz hmem
    have ho : z ∈ interiorHits f (δ i) := hhit i ▸ hz
    exact hf.no_triples i z ho ((hother i z (mem_closedBall_zero_iff.mpr ho.1.le)).mp hmem)
  have himm (i : ι) (z : ℂ) (hz : ‖z‖ ≤ 1) (hzE : z ∉ E i) :
      Injective (mfderiv IPlane IFour (δV i) z) :=
    (hrank i z (mem_closedBall_zero_iff.mpr hz) hzE).mpr
      (hregular i z (mem_closedBall_zero_iff.mpr hz) hzE).1
  have huniq (i : ι) (z : ℂ) (hz : ‖z‖ ≤ 1) (hzE : z ∉ E i)
      (w : ℂ) (hw : ‖w‖ ≤ 1) (h : δV i w = δV i z) : w = z :=
    (hregular i z (mem_closedBall_zero_iff.mpr hz) hzE).2 w (mem_closedBall_zero_iff.mpr hw)
      ((hfib i i w (mem_closedBall_zero_iff.mpr hw) z (mem_closedBall_zero_iff.mpr hz)).mp h)
  have hcrossV (i j : ι) (hij : i ≠ j) :
      {z : ℂ | ‖z‖ < 1 ∧ δV i z ∈ δV j '' closedBall (0:ℂ) 1}.Finite := by
    apply (hcross i j hij).subset
    intro z hz
    exact ⟨hz.1, (hdisk i j z (mem_closedBall_zero_iff.mpr hz.1.le)).mp hz.2⟩
  have hqotherV (i : ι) : δV i (q i) ∉ otherDisks (fun j => (δV j : ℂ → V)) i :=
    fun hh => hqother i ((hother i (q i) (sphere_subset_closedBall (hq i))).mp hh)
  let QV : Set V := e ⁻¹' Q
  have hQV : IsClosed QV := hQ.preimage hecont
  have hQvalue (i : ι) (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
      δV i z ∈ QV ↔ δ i z ∈ Q := by
    change (δV i z).val.val ∈ Q ↔ δ i z ∈ Q
    have hez : (δV i z).val.val = δ i z := heq i hz
    rw [hez]
  have hfiniteQV (i : ι) : {z : ℂ | ‖z‖ < 1 ∧ δV i z ∈ QV}.Finite := by
    apply (hfiniteQ i).subset
    intro z hz
    exact ⟨hz.1, (hQvalue i z (mem_closedBall_zero_iff.mpr hz.1.le)).mp hz.2⟩
  have hqQV (i : ι) : δV i (q i) ∉ QV :=
    fun hh => hqQ i ((hQvalue i (q i) (sphere_subset_closedBall (hq i))).mp hh)
  have havoidV (i : ι) (z : ℂ) (hz : z ∈ interiorHits fV (δV i)) : δV i z ∉ QV := by
    intro hh
    have ho : z ∈ interiorHits f (δ i) := hhit i ▸ hz
    exact havoid i z ho ((hQvalue i z (mem_closedBall_zero_iff.mpr ho.1.le)).mp hh)
  have hPV : ∀ x ∈ P, fV x ∈ boundaries (fun i => (δV i : ℂ → V)) ∪ QV := by
    intro x hx
    rcases hP x hx with hb | hb
    · obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp hb
      exact Or.inl (mem_iUnion.mpr ⟨i,z,hz,hinj
        ((heq i (sphere_subset_closedBall hz)).trans (hzx.trans (hfV x).symm))⟩)
    · exact Or.inr (by change (fV x).val.val ∈ Q; rw [hfV]; exact hb)
  obtain ⟨gV, hgp, hclear, hH, hfix, hagree, hQagree, hstep⟩ :=
    protectedFiniteRegularClearingTarget_holds (I:=I) (J:=IFour) (M:=V) (N:=Z) (ι:=ι)
      (by simp [EFour]) metric (fun i => δV i) (fun i => (δV i).continuous.continuousOn)
      E hE hsV himm huniq hcrossV q (fun i => mem_sphere_zero_iff_norm.mp (hq i)) hqE hqotherV
      QV hQV hfiniteQV hqQV fV hfVs hfVi fV.continuous.isProperMap hfam havoidV P hPV
  obtain ⟨g, hg, hc, hH', hf', ha', hs'⟩ :=
    original_clearing_pushforward (I:=I) (J:=JFour) (K:=IFour)
      e hinj he P fV gV f hfV (fun i => δV i) δ
      (fun i _ hz => heq i hz) hclear hH hfix hagree hstep
  have hge : (g : Z → X) = e ∘ gV := funext hg
  have hQg : ProtectedAgreement f g Q := by
    have hh := ProtectedAgreement.postcompose e Q hQagree
    change ProtectedAgreement (e ∘ fV) (e ∘ gV) Q at hh
    rw [hfe, ← hge] at hh
    exact hh
  have hempty (i : ι) : interiorHits g (δ i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, x, hx⟩
    exact Set.disjoint_left.mp (hc i) (mem_range_self x)
      ⟨z, mem_ball_zero_iff.mpr hz, hx.symm⟩
  have heopen : IsOpenEmbedding e :=
    (nativeInteriorOpen X).isOpen.isOpenEmbedding_subtypeVal.comp V.isOpen.isOpenEmbedding_subtypeVal
  have hposg (i : ι) : Position (I:=I) (J:=JFour) g (δ i) (E i) (q i) := by
    refine { smooth := ?_
             immersion := ?_
             proper := g.continuous.isProperMap
             normal := ?_
             finite_hits := ?_
             interior := ?_
             exit := ?_ }
    · rw [hge]
      exact he.contMDiff.comp (hgp.position i).smooth
    · intro x
      rw [hge]
      exact ((he (gV x)).isDiffImmersionAt (by simp)).comp ((hgp.position i).immersion x)
    · exact normalData_openEmbedding e heopen gV g hg (hgp.position i).normal
    · rw [hempty i]
      exact finite_empty
    · intro z hz
      exact False.elim (show z ∈ (∅ : Set ℂ) from hempty i ▸ hz)
    · obtain ⟨a⟩ := (hf.position i).exit
      have hb : δ i (q i) ∈ boundaries δ := mem_iUnion.mpr ⟨i,q i,hq i,rfl⟩
      have ha : f (a.chart.symm 0) ∈ boundaries δ := a.center_value.symm ▸ hb
      exact a.transfer (ha'.2 _ ha) (fun x hx => a.unique x ((ha'.1 x _ hb).mp hx))
  have hfamg : FamilyPosition (I:=I) (J:=JFour) g δ E q := by
    refine ⟨hposg, ?_⟩
    intro i z hz
    exact False.elim (show z ∈ (∅ : Set ℂ) from hempty i ▸ hz)
  exact ⟨g, hfamg, hc, hH', hf', ha', hQg, hs'⟩

end Poincare4D.ActualNativeProtectedFamilyClearing
#print axioms Poincare4D.ActualNativeProtectedFamilyClearing.nativeProtectedFamilyClearingTarget_holds
