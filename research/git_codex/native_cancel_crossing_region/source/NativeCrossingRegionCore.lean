import NativeCrossingGluing
import NativePAnnulusMiddleEntryHelpers
import NativeTubeHighQPositiveTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeCrossingRegionTargets
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
  (G : NativeGood C K hg hε hchart hlt)
local notation "k" => (parameters C K hg hε hchart hlt)


include hg hε hchart hlt K

include G

variable (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget
  (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))

include Hhigh in
theorem continuousOn_lyapunov_crossing {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB) :
    ContinuousOn (lyapunovFunction C K hg hε hchart hlt) (crossingRegion C K hg hε hchart hlt ρs) := by
  intro z hz
  by_cases hpB : z∈pBall C
  · have hev : (fun w=>CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm w))=ᶠ[𝓝 z]
        lyapunovFunction C K hg hε hchart hlt := by
      filter_upwards [(isOpen_pBall D F hg hp hq hε hchart hlt C K G).mem_nhds hpB] with w hw
      exact (lyapunov_of_pBall D F hg hp hq hε hchart hlt C K hw).symm
    exact ((continuousAt_pDefect D F hg hp hq hε hchart hlt C K G hpB
      (p_inverse_nonzero_of_crossing D F hg hp hq hε hchart hlt C K G hAs hz hpB)).congr hev).continuousWithinAt
  by_cases hqB : z∈qBall C
  · have hev : (fun w=>qAxialDefect C ((D.chart q hq).χ.symm w))=ᶠ[𝓝 z]
        lyapunovFunction C K hg hε hchart hlt := by
      filter_upwards [(isOpen_qBall D F hg hp hq hε hchart hlt C K G).mem_nhds hqB] with w hw
      exact (lyapunov_of_qBall D F hg hp hq hε hchart hlt C K hw).symm
    exact ((continuousAt_qDefect D F hg hp hq hε hchart hlt C K G hqB
      (q_data_of_crossing D F hg hp hq hε hchart hlt C K G hz hqB).1).congr hev).continuousWithinAt
  have hzM : z∈middle C K hg hε hchart hlt := by
    rcases hz with (hA|hM)|hQ
    · exact False.elim (hpB (pClosedAnnulus_subset_pBall D F hp hq hε hchart C ρs hA))
    · exact hM
    · exact False.elim (hqB (qPositive_subset_qBall D F hg hp hq hε hchart hlt C K G hQ))
  have hlo : (k).middle.lo₂<g z := by
    rcases hzM.2.1.eq_or_lt with h|h
    · have hA := middle_lo₂_annulus D F hg hp hq hε hchart hlt C K G hsB hzM h.symm
      exact False.elim (hpB (pClosedAnnulus_subset_pBall D F hp hq hε hchart C ρs hA))
    · exact h
  have hhi : g z<(k).middle.hi₁ := by
    rcases hzM.2.2.eq_or_lt with h|h
    · have hQ := Hhigh D F hp hq hg hε hchart hlt C K G z hzM.1 h.ge
      exact False.elim (hqB (qPositive_subset_qBall D F hg hp hq hε hchart hlt C K G hQ))
    · exact h
  have hT := (k).middle.carrier_subset_orientedTube hg hzM.1
  have hc : ContinuousAt (fun w=>sheetAxialDefect C ((k).middle.ζ w)) z :=
    (hasFDerivAt_sheetAxialDefect D F hg hp hq hε hchart hlt C K G
      ((middle_norm D F hg hp hq hε hchart hlt C K G hzM).trans_lt G.hδ'δ'')).continuousAt.comp
        (TransverseField.mdifferentiableAt_ζ F hq hg hT.1).continuousAt
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (lyapunov_of_middle D F hg hp hq hε hchart hlt C K G hzM)
  have hO : {w | (k).middle.lo₂<g w ∧ g w<(k).middle.hi₁}∈𝓝 z :=
    ((isOpen_lt continuous_const hg.continuous).inter (isOpen_lt hg.continuous continuous_const)).mem_nhds ⟨hlo,hhi⟩
  filter_upwards [nhdsWithin_le_nhds hO,self_mem_nhdsWithin] with w hw hwC
  exact lyapunov_of_middle D F hg hp hq hε hchart hlt C K G
    (middle_of_crossing_between D F hg hp hq hε hchart hlt C K G hwC hw.1 hw.2)

theorem pDefect_antitone_on {ρs : ℝ} (hAs : C.data.ρA≤ρs)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    (x : CappedCylinder (U:Set P)) {s t : ℝ}
    (hb : ∀ u∈Icc s t,Φ u x∈pBall C)
    (hc : ∀ u∈Icc s t,Φ u x∈crossingRegion C K hg hε hchart hlt ρs) :
    AntitoneOn (fun u=>CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm (Φ u x))) (Icc s t) := by
  obtain ⟨hrate,hderiv⟩ := PNormalizedDefect.nativePNormalizedDefectTarget_holds
    D F hg hp hq hε hchart hlt C K
  have hd : ∀ u∈Icc s t,HasDerivAt
      (fun v=>CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm (Φ v x)))
      (CancelModel.axialDefectDeriv C.e₁ ((D.chart p hp).χ.symm (Φ u x))
        (PChartFlowRates.actualPVelocity (k) ((D.chart p hp).χ.symm (Φ u x)))) u := by
    intro u hu
    exact hderiv Φ hΦ x u (hb u hu)
      (p_inverse_nonzero_of_crossing D F hg hp hq hε hchart hlt C K G hAs (hc u hu) (hb u hu))
  exact NativeQPositiveFaceCore.antitoneOn_Icc_of_hasDerivAt_nonpos' hd (fun u hu=>
    (hrate _ (pBall_inverse_sq D F hg hp hq hε hchart hlt C K (hb u (Ioo_subset_Icc_self hu)))
      (p_inverse_nonzero_of_crossing D F hg hp hq hε hchart hlt C K G hAs
        (hc u (Ioo_subset_Icc_self hu)) (hb u (Ioo_subset_Icc_self hu)))).1)

theorem middle_sheet_rate0 (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hzM : z∈middle C K hg hε hchart hlt) :
    ∃ r : ℝ,HasDerivAt (fun t=>sheetAxialDefect C ((k).middle.ζ (Φ t z))) r 0 ∧ r≤0 := by
  have hT := (k).middle.carrier_subset_orientedTube hg hzM.1
  have hzmd := TransverseField.mdifferentiableAt_ζ F hq hg hT.1
  have key : ∀ y,Φ 0 z=y →
      MDifferentiableAt fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) (k).middle.ζ y →
      HasDerivAt (fun t=>(k).middle.ζ (Φ t z))
        ((NormedSpace.fromTangentSpace ((k).middle.ζ y))
          (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)))
            (k).middle.ζ y ((k).field y))) 0 := by
    rintro y rfl hy
    exact TransverseVelocity.hasDerivAt_comp_integralCurve' (hΦ z) hy
  have hd := key z (Φ.map_zero_apply z) hzmd
  rw [NativeMiddleNewFlowDerivatives.dζ_field D F hp hq hg hε hchart hlt ⟨C,K⟩
    hT hzM.2.1 hzM.2.2] at hd
  have hv := (middle_norm D F hg hp hq hε hchart hlt C K G hzM).trans_lt G.hδ'δ''
  have hF : HasFDerivAt (sheetAxialDefect C)
      (fderiv ℝ (sheetAxialDefect C) ((k).middle.ζ z)) ((k).middle.ζ (Φ 0 z)) := by
    rw [Φ.map_zero_apply]
    exact (hasFDerivAt_sheetAxialDefect D F hg hp hq hε hchart hlt C K G hv).differentiableAt.hasFDerivAt
  have hs := hF.comp_hasDerivAt (0:ℝ) hd
  rw [map_smul,smul_eq_mul] at hs
  refine ⟨_,hs,?_⟩
  have hlam : 0<(k).middle.lam := CanonicalFullCancelConsts.middleParameters_lam_pos
    (C:=⟨C,K⟩) hg hε hchart hlt
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (mul_nonneg hlam.le ((k).middle.β'_nonneg z))))
    (fderiv_sheet_self_nonneg D F hg hp hq hε hchart hlt C K G hv)

theorem sheet_antitone_on (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    (x : CappedCylinder (U:Set P)) {s t : ℝ}
    (hb : ∀ u∈Icc s t,Φ u x∈middle C K hg hε hchart hlt) :
    AntitoneOn (fun u=>sheetAxialDefect C ((k).middle.ζ (Φ u x))) (Icc s t) := by
  have hd : ∀ u∈Icc s t,∃ r : ℝ,HasDerivAt (fun v=>sheetAxialDefect C ((k).middle.ζ (Φ v x))) r u ∧ r≤0 := by
    intro u hu
    obtain ⟨r,hd,hr⟩ := middle_sheet_rate0 D F hg hp hq hε hchart hlt C K G Φ hΦ (hb u hu)
    exact ⟨r,FlowCompactLyapunov.hasDerivAt_comp_flow_shift Φ
      (L:=fun z=>sheetAxialDefect C ((k).middle.ζ z)) (x:=x) (t:=u) (r:=r) hd,hr⟩
  refine antitoneOn_of_deriv_nonpos (convex_Icc s t) ?_ ?_ ?_
  · intro u hu
    obtain ⟨r,hd,_⟩ := hd u hu
    exact hd.continuousAt.continuousWithinAt
  · intro u hu
    obtain ⟨r,hd,_⟩ := hd u (interior_subset hu)
    exact hd.differentiableAt.differentiableWithinAt
  · intro u hu
    obtain ⟨r,hd,hr⟩ := hd u (interior_subset hu)
    rw [hd.deriv]
    exact hr

include Hhigh in
theorem lyapunov_antitone_segment {ρs : ℝ} (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    (x : CappedCylinder (U:Set P)) (T : ℝ)
    (hT : ∀ s∈Icc 0 T,Φ s x∈crossingRegion C K hg hε hchart hlt ρs) :
    AntitoneOn (fun s=>lyapunovFunction C K hg hε hchart hlt (Φ s x)) (Icc 0 T) := by
  have hγ : Continuous (fun t : ℝ=>Φ t x) := (hΦ x).continuous
  refine CrossingFlowTools.antitoneOn_Icc_of_right_local
    ((continuousOn_lyapunov_crossing D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB).comp
      hγ.continuousOn (fun s hs=>hT s hs)) (fun t ht=>?_)
  have hct := hT t (Ico_subset_Icc_self ht)
  by_cases hpB : Φ t x∈pBall C
  · obtain ⟨d,hd,hmem⟩ := PAnnulusMiddleEntry.exists_Icc_curve_mem_open hγ
      (isOpen_pBall D F hg hp hq hε hchart hlt C K G) hpB
    refine ⟨d,hd,fun s hs hsT=>?_⟩
    have hbSeg : ∀ u∈Icc t s,Φ u x∈pBall C := fun u hu=>hmem u ⟨hu.1,hu.2.trans hs.2⟩
    have hcSeg : ∀ u∈Icc t s,Φ u x∈crossingRegion C K hg hε hchart hlt ρs :=
      fun u hu=>hT u ⟨ht.1.trans hu.1,hu.2.trans hsT⟩
    have ha := pDefect_antitone_on D F hg hp hq hε hchart hlt C K G hAs Φ hΦ x hbSeg hcSeg
    rw [lyapunov_of_pBall D F hg hp hq hε hchart hlt C K (hbSeg s (right_mem_Icc.2 hs.1.le)),
      lyapunov_of_pBall D F hg hp hq hε hchart hlt C K hpB]
    exact ha (left_mem_Icc.2 hs.1.le) (right_mem_Icc.2 hs.1.le) hs.1.le
  by_cases hqB : Φ t x∈qBall C
  · obtain ⟨d,hd,hmem⟩ := PAnnulusMiddleEntry.exists_Icc_curve_mem_open hγ
      (isOpen_qBall D F hg hp hq hε hchart hlt C K G) hqB
    refine ⟨d,hd,fun s hs hsT=>?_⟩
    have hbSeg : ∀ u∈Icc t s,Φ u x∈qBall C := fun u hu=>hmem u ⟨hu.1,hu.2.trans hs.2⟩
    have hcSeg : ∀ u∈Icc t s,Φ u x∈crossingRegion C K hg hε hchart hlt ρs :=
      fun u hu=>hT u ⟨ht.1.trans hu.1,hu.2.trans hsT⟩
    have hsig := fun u hu=>(q_data_of_crossing D F hg hp hq hε hchart hlt C K G (hcSeg u hu) (hbSeg u hu)).2
    have hQ0 := (q_data_of_crossing D F hg hp hq hε hchart hlt C K G hct hqB).1
    have hle := qAxialDefect_le_on_segment D F hg hp hq hε hchart hlt C K G Φ hΦ x hs.1.le hbSeg hsig hQ0
    rw [lyapunov_of_qBall D F hg hp hq hε hchart hlt C K (hbSeg s (right_mem_Icc.2 hs.1.le)),
      lyapunov_of_qBall D F hg hp hq hε hchart hlt C K hqB]
    exact hle
  have hm : Φ t x∈middle C K hg hε hchart hlt := by
    rcases hct with (hA|hM)|hQ
    · exact False.elim (hpB (pClosedAnnulus_subset_pBall D F hp hq hε hchart C ρs hA))
    · exact hM
    · exact False.elim (hqB (qPositive_subset_qBall D F hg hp hq hε hchart hlt C K G hQ))
  have hlo : (k).middle.lo₂<g (Φ t x) := by
    rcases hm.2.1.eq_or_lt with h|h
    · have hA := middle_lo₂_annulus D F hg hp hq hε hchart hlt C K G hsB hm h.symm
      exact False.elim (hpB (pClosedAnnulus_subset_pBall D F hp hq hε hchart C ρs hA))
    · exact h
  have hhi : g (Φ t x)<(k).middle.hi₁ := by
    rcases hm.2.2.eq_or_lt with h|h
    · have hQ := Hhigh D F hp hq hg hε hchart hlt C K G (Φ t x) hm.1 h.ge
      exact False.elim (hqB (qPositive_subset_qBall D F hg hp hq hε hchart hlt C K G hQ))
    · exact h
  have hO : Φ t x∈(k).middle.orientedTube∩{w | (k).middle.lo₂<g w ∧ g w<(k).middle.hi₁} :=
    ⟨(k).middle.carrier_subset_orientedTube hg hm.1,hlo,hhi⟩
  obtain ⟨d,hd,hmem⟩ := PAnnulusMiddleEntry.exists_Icc_curve_mem_open hγ
    (((k).middle.isOpen_orientedTube hg).inter
      ((isOpen_lt continuous_const hg.continuous).inter (isOpen_lt hg.continuous continuous_const))) hO
  refine ⟨d,hd,fun s hs hsT=>?_⟩
  have hbSeg : ∀ u∈Icc t s,Φ u x∈middle C K hg hε hchart hlt := by
    intro u hu
    have hmem := hmem u ⟨hu.1,hu.2.trans hs.2⟩
    exact middle_of_crossing_between D F hg hp hq hε hchart hlt C K G
      (hT u ⟨ht.1.trans hu.1,hu.2.trans hsT⟩) hmem.2.1 hmem.2.2
  have ha := sheet_antitone_on D F hg hp hq hε hchart hlt C K G Φ hΦ x hbSeg
  rw [lyapunov_of_middle D F hg hp hq hε hchart hlt C K G (hbSeg s (right_mem_Icc.2 hs.1.le)),
    lyapunov_of_middle D F hg hp hq hε hchart hlt C K G hm]
  exact ha (left_mem_Icc.2 hs.1.le) (right_mem_Icc.2 hs.1.le) hs.1.le

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCrossingRegionCore
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeCrossingRegionTargets
variable [T2Space P]

/-- Exact frozen antitone Target, with DS-203's exact frozen Prop as the
sole explicit temporary Core hypothesis. -/
theorem nativeCrossingLyapunovAntitoneTarget_of_high
    (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeCrossingLyapunovAntitoneTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G ρs hAs hsB _hcut Φ k hΦ x T hT
  exact CrossingRegion.lyapunov_antitone_segment D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ x T hT

#print axioms nativeCrossingLyapunovAntitoneTarget_of_high
end Poincare4D.NativeRelativeCriticalSwap.NativeCrossingRegionCore
