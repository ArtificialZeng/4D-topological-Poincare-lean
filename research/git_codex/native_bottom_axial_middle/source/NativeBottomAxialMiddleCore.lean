import NativeBottomAxialMiddleTarget
import NativeBottomQAdapters
import NativePBallMiddle
import NativeCrossingGluing

/-! Native special axial-middle to bottom, reference CancelFlowExit:1009–1058.
The given-flow crossing hit and Lyapunov inputs remain explicit; all other
geometry is consumed from existing proven native suppliers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomAxialMiddle
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativePFirstAxialEntryTargets NativePInnerAngularExitTargets NativeReachBottomLeaves
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Reference CancelFlowTools:153–169, specialized real calculus. -/
theorem eventually_lt_left_of_hasDerivAt_pos {f : ℝ→ℝ} {r t : ℝ}
    (hr : 0<r) (hf : HasDerivAt f r t) : ∀ᶠ s in 𝓝[<] t, f s<f t := by
  have hslope := hasDerivAt_iff_tendsto_slope.1 hf
  have hev : ∀ᶠ s in 𝓝[<] t,0<slope f t s :=
    (tendsto_order.1 (hslope.mono_left (nhdsWithin_mono _ fun s (hs : s<t)=>hs.ne))).1 0 hr
  filter_upwards [hev,self_mem_nhdsWithin] with s hs hst
  have hst' : s<t := hst
  rw [slope_def_field] at hs
  have hneg : s-t<0 := by linarith
  have hsub : f s-f t<0 := by
    by_contra hle
    push Not at hle
    have hdiv := div_nonpos_of_nonneg_of_nonpos hle hneg.le
    linarith
  linarith

/-- Reference CancelFlowExit:1009–1058 on the original capped W.
The two global crossing obligations remain explicit until LEAD-006 lands.
No p-ball-bottom or generic crossing-bottom premise occurs. -/
theorem nativeAxialMiddleBottom_of_crossing
    (Hhit : NativeCrossingRegionTargets.nativeCrossingRegionHitTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    (Hanti : NativeCrossingRegionTargets.nativeCrossingLyapunovAntitoneTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    NativeReachBottomLeaves.nativeAxialMiddleBottom
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hΦ ρs hcontrols x hxPA hxM hheight
  rcases hcontrols with ⟨hAs,hsB,hcut,hweight⟩
  have hxCross : x∈NativeCrossingRegionTargets.crossingRegion C K hg hε hchart hlt ρs :=
    Or.inl (Or.inr hxM)
  obtain ⟨t,ht,htF,hall⟩ := Hhit D F hg hp hq hε hchart hlt C K G
    ρs hAs hsB hcut Φ hΦ x hxCross
  rcases htF with hS | ⟨hR,hM⟩
  · exfalso
    obtain ⟨y₀,hy₀,hy₀t⟩ := hS
    have hy₀' : morseNorm 5 y₀=ρs := hy₀
    have hyB : morseNorm 5 y₀≤C.data.ρB := hy₀'.le.trans hsB.le
    have hy₀sq : morseNorm 5 y₀^2<3*ε :=
      (pow_le_pow_left₀ (ModelField.morseNorm_nonneg _) hyB 2).trans_lt
        (PInnerAngularExit.rhoB_sq_lt_three C hε hchart)
    have htp : Φ t x∈NativeCrossingRegionTargets.pBall C := ⟨y₀,hy₀sq,hy₀t⟩
    have hsymm : (D.chart p hp).χ.symm (Φ t x)=y₀ := by
      rw [←hy₀t]
      exact (D.chart p hp).χ.left_inv (PFirstAxialEntry.closed_coordinate_source C hyB)
    have hxp : x∈NativeCrossingRegionTargets.pBall C := by
      obtain ⟨y,hy,rfl⟩ := hxPA
      exact ⟨y,(pow_le_pow_left₀ (ModelField.morseNorm_nonneg _) hy.2.1 2).trans_lt
        (PInnerAngularExit.rhoB_sq_lt_three C hε hchart),rfl⟩
    have hB := (PAnnulusMiddleEntry.inverse_mem_annulus C K hxPA).2.2
    have hmono := Hanti D F hg hp hq hε hchart hlt C K G
      ρs hAs hsB hcut Φ hΦ x t hall
    have hL := hmono (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    dsimp only at hL
    rw [Φ.map_zero_apply,
      CrossingRegion.lyapunov_of_pBall D F hg hp hq hε hchart hlt C K hxp,
      CrossingRegion.lyapunov_of_pBall D F hg hp hq hε hchart hlt C K htp,
      hsymm] at hL
    have hBy₀ : CancelModel.axialDefect C.e₁ y₀≤K.τ^2/4 := hL.trans hB
    have hdot := PAxialAnnulusGeometry.inner_sphere_dot_positive hg hε hchart hlt
      C K ρs hAs hsB hcut hy₀' hBy₀
    have hd := PFirstAxialEntry.morseNormSq_rate k Φ hΦ x t htp
    rw [hsymm] at hd
    have hev := eventually_lt_left_of_hasDerivAt_pos
      (by linarith : 0<2*CancelModel.dot y₀ (PChartFlowRates.actualPVelocity k y₀)) hd
    have hflt : g (Φ t x)<k.middle.lo₂ := by
      have hlev := LevelTransition.index_zero_level (hkp:=C.data.hkp) hp
        (hyB.trans (C.data.right.le.trans (D.hrm p hp).2))
      have hB2 := CrossingRegion.rhoB_sq D F hg hp hq hε hchart hlt C K
      have hs0 : 0<ρs := C.data.rhoA_pos.trans_le hAs
      have hs2 : ρs^2<C.data.ρB^2 := pow_lt_pow_left₀ hsB hs0.le two_ne_zero
      rw [hy₀'] at hlev
      change g (Φ t x)<g p+C.data.γ+bufferEta D hp hq ε/4
      rw [←hy₀t,hlev]
      linarith
    have htpos : 0<t := by
      rcases ht.eq_or_lt with heq | hpos
      · rw [←heq,Φ.map_zero_apply,hheight] at hflt
        exact (lt_irrefl _ hflt).elim
      · exact hpos
    have hO : Φ t x∈NativeCrossingRegionTargets.pBall C∩{w|g w<k.middle.lo₂} := ⟨htp,hflt⟩
    have hmem : ∀ᶠ s in 𝓝[<] t,
        Φ s x∈NativeCrossingRegionTargets.pBall C∩{w|g w<k.middle.lo₂} :=
      nhdsWithin_le_nhds (((hΦ x).continuous).continuousAt.preimage_mem_nhds
        (((CrossingRegion.isOpen_pBall D F hg hp hq hε hchart hlt C K G).inter
          (isOpen_lt hg.continuous continuous_const)).mem_nhds hO))
    obtain ⟨s,⟨hltN,hsp,hsf⟩,hs⟩ := ((hev.and hmem).and (Ioo_mem_nhdsLT htpos)).exists
    have hsf' : g (Φ s x)<k.middle.lo₂ := hsf
    have hsC := hall s ⟨hs.1.le,hs.2.le⟩
    rw [hsymm,hy₀'] at hltN
    rcases hsC with (hA|hT)|hR
    · have hA' := (CrossingRegion.pClosedAnnulus_inverse (D:=D) (F:=F) (hp:=hp) (hq:=hq) (C:=C) hA).1
      have hs0 : 0≤ρs := C.data.rhoA_pos.le.trans hAs
      have h2 := pow_le_pow_left₀ hs0 hA' 2
      linarith
    · have hT' : k.middle.lo₂≤g (Φ s x) := hT.2.1
      linarith
    · have hR' := CrossingRegion.hi₁_le_of_qPositive D F hg hp hq hε hchart hlt C K G hR
      change k.middle.hi₁≤g (Φ s x) at hR'
      have hlohi : k.middle.lo₂<k.middle.hi₁ :=
        NativeQPositiveFaceCore.lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G
      linarith
  · obtain ⟨T,hT,hfT⟩ := NativeBottomQAdapters.nativeQPositiveNonpositiveBottom_holds
      D F hg hp hq hε hchart hlt C K G Φ hΦ (Φ t x) hR hM
    refine ⟨t+T,add_nonneg ht hT,?_⟩
    rw [add_comm t T,Φ.map_add]
    exact hfT

#print axioms nativeAxialMiddleBottom_of_crossing
end Poincare4D.NativeRelativeCriticalSwap.NativeBottomAxialMiddle
