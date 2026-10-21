import NativeMiddleTubeBasinTarget
import NativeCancelHdB

/-! Recovery of the two unchanged DS193 targets.
DeepSeek's complete uncompiled DS193 draft is preserved under snapshots/.
This Codex recovery retains its raw-band/DS192-width/basin outline and calls
Claude's existing public CancelHdB.w_eq_sheet_ζ / flowedSheet_ζ instead of
reproving the one-dimensional sheet geometry. No FullConsts/Good is input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeMiddleTubeBasinTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CancelBufferCone NativeLevelTransitionTargets NativeTransverseFieldTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The exact whole-closed-tube inverse target, using the already proved
actual oriented-sheet helpers. All band/strip/orientation and norm facts are
obtained from the original raw C and literal closed-tube membership. -/
theorem nativeMiddleTubeSheetInverseTarget_proof [T2Space P] :
    nativeMiddleTubeSheetInverseTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C δPrime hδPrime hrad x hx
  dsimp only
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at buf
  have hη : 0 < bufferEta D hp hq ε := buf.eta_pos
  have hreg : g ⁻¹' Ioo C.data.lo C.data.hi ⊆ F.regularFlowDomain (g q-C.data.ν) := by
    rw [C.lo_eq,C.hi_eq,C.nu_eq]
    intro z hz
    exact buf.tube_flow_domain ⟨hz.1.le,hz.2.le⟩
  have hlo : C.data.lo < g p+C.data.γ-bufferEta D hp hq ε/2 := by
    rw [C.lo_eq,C.gamma_eq]
    linarith
  have hhi : g q-C.data.ν+bufferEta D hp hq ε/2 < C.data.hi := by
    rw [C.hi_eq,C.nu_eq]
    linarith
  have hc₂ab : g q-C.data.ν ∈ Ioo a b :=
    CancelMiddleTube.reference_level_mem_strip (D:=D) hq C.data.hkq C.data.hν hrad
  have hxOT := CancelMiddleTube.closedFlowTube_subset_orientedTube
    F hq hg C.data.hkq C.data.hν rfl C.sigma_cases hlo hhi hrad hreg hx
  have hσu : 0 < C.σ * negativeCoordinate (D.chart q hq).hk C.data.hkq C.data.u₀ :=
    C.sigma_forward
  have hσx : 0 < C.σ * negativeCoordinate (D.chart q hq).hk C.data.hkq
      (nativeTransverseCoordinates F hq (g q-C.data.ν) x) := hxOT.2
  have hw := CancelHdB.w_eq_sheet_ζ F hq hg C.data.hν rfl hreg hc₂ab
    C.data.hkq C.data.u_pure C.data.u_sq hσu hxOT.1 hσx
  have hH := CancelHdB.flowedSheet_ζ F hq hg (c₁:=g p+C.data.γ)
    C.data.hν rfl hreg hc₂ab C.data.hkq C.data.u_pure C.data.u_sq hσu hxOT.1 hσx
  have hneg := TransverseField.normSq_negPart_w F hq hg rfl hreg hc₂ab hxOT.1
  have hnorm : morseNorm 5 (nativeTransverseCoordinates F hq (g q-C.data.ν) x)^2 =
      2*‖nativeTransverseZeta F hq (g q-C.data.ν) x‖^2+2*C.data.ν := by
    rw [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk,hneg]
    change ‖nativeTransverseZeta F hq (g q-C.data.ν) x‖^2+2*C.data.ν+
      ‖nativeTransverseZeta F hq (g q-C.data.ν) x‖^2 = _
    ring
  obtain ⟨_hheight,y,hy,hyx⟩ := hx
  change (D.chart q hq).χ y = F.π (g q-C.data.ν) x at hyx
  have hyrm := CancelMiddleTube.morseNorm_lt_rm_of_mem_qTubeCoordinates hq C.data.hkq hrad hy
  have hwy : nativeTransverseCoordinates F hq (g q-C.data.ν) x = y := by
    unfold nativeTransverseCoordinates
    rw [←hyx,
      (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y (hyrm.le.trans (D.hrm q hq).2))]
  have hquad : morseNorm 5 (nativeTransverseCoordinates F hq (g q-C.data.ν) x)^2 ≤
      2*δPrime^2+2*C.data.ν := by
    rw [hwy]
    exact hy.1
  have hzsq : ‖nativeTransverseZeta F hq (g q-C.data.ν) x‖^2 ≤ δPrime^2 := by
    linarith
  have hz := Real.sqrt_le_sqrt hzsq
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq hδPrime.le] at hz
  exact ⟨hw,hz,hH.symm⟩

/-- DS192's actual sheet neighborhood gives a positive width ceiling BEFORE
FullConsts selection. Every smaller closed tube belongs to the same original
p basin, including its lower height face and its full closed-width boundary. -/
theorem nativeMiddleTubeBasinTarget_proof [T2Space P] :
    nativeMiddleTubeBasinTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C
  obtain ⟨r,hr,hball⟩ := NativeSheetNeighborhoodTargets.nativeSheetNeighborhoodTarget_proof
    (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) D F hg hp hq hε hchart hlt C
  let δ₀ : ℝ := min (r/2) (Real.sqrt ε/2)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (div_pos (Real.sqrt_pos.2 hε) two_pos)
  have hδ₀r : δ₀ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδ₀ε : δ₀^2 < ε := by
    have hle : δ₀ ≤ Real.sqrt ε/2 := min_le_right _ _
    have hs := pow_le_pow_left₀ hδ₀.le hle 2
    have hroot := Real.sq_sqrt hε.le
    nlinarith
  have hν : C.data.ν < ε := by
    rw [C.nu_eq]
    unfold upperEps
    linarith [(hchart q hq).1]
  have hwidth : 2*δ₀^2+2*C.data.ν < D.rm q hq^2 := by
    linarith [(hchart q hq).2]
  refine ⟨δ₀,hδ₀,hδ₀ε,hwidth,?_⟩
  intro δPrime hδPrime hδle x hx
  have hδsq : δPrime^2 ≤ δ₀^2 := pow_le_pow_left₀ hδPrime.le hδle 2
  have hrad : 2*δPrime^2+2*C.data.ν < D.rm q hq^2 := by linarith
  obtain ⟨_hw,hv,horbit⟩ := nativeMiddleTubeSheetInverseTarget_proof
    (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) D F hg hp hq hε hchart hlt C
      δPrime hδPrime hrad x hx
  have hvlt : ‖nativeTransverseZeta F hq (g q-C.data.ν) x‖ < r :=
    hv.trans_lt (hδle.trans_lt hδ₀r)
  obtain ⟨_hvε,hH,_hax⟩ := hball (nativeTransverseZeta F hq (g q-C.data.ν) x) hvlt
  obtain ⟨z,hz,hzχ⟩ := hH
  change morseNorm 5 z^2 < 3*ε at hz
  have hzrm : morseNorm 5 z < D.rm p hp := by
    apply lt_of_pow_lt_pow_left₀ 2 (D.rm_pos p hp).le
    linarith [(hchart p hp).2]
  have hbasin : flowedTransitionSheet F hq (g p+C.data.γ) (g q-C.data.ν)
      C.data.ν C.data.u₀ (nativeTransverseZeta F hq (g q-C.data.ν) x) ∈
      F.indexZeroBasin p hp := by
    refine ⟨0,le_rfl,?_⟩
    rw [F.flow_zero]
    exact ⟨z,hzrm,hzχ⟩
  rw [←horbit] at hbasin
  exact (F.flow_mem_indexZeroBasin_iff C.data.hkp (g x-(g p+C.data.γ))).1 hbasin

end Poincare4D.NativeRelativeCriticalSwap.NativeMiddleTubeBasinTargets
