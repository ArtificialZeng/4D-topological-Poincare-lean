import NativeMiddleNewFlowDerivatives
import FlowCompactLyapunov

/-! Exact actual middle finite-exit target. No Good, compactness, derivative,
flow, uniqueness or desired-exit certificate is a raw input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowEscape
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (CC : CanonicalFullCancelConsts D F hp hq ε)
local notation "k" => (canonicalFieldParameters D F hp hq hg hε hchart hlt CC)
open NativeCancelFieldAssembly.Parameters NativeMiddleField.Parameters
open DifferentialGeometry.Topology.Morse.CellAttachment CancelModel
open NativeTransverseFieldTargets


/-- Compactness of the ACTUAL middle set is derived from old D.compact and
old strict gradient decrease; it is not a properness or tube input. -/
theorem compact_middle : IsCompact ((k).middle.carrier ∩ g ⁻¹' Icc (k).middle.lo₂ (k).middle.hi₁) := by
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have hη : 0<bufferEta D hp hq ε := buf.eta_pos
  have hac : a≤(k).middle.c₁-(k).middle.η/2 := by
    change a≤g p+CC.cone.data.γ-bufferEta D hp hq ε/2
    rw [CC.cone.gamma_eq]
    have H : a<g p+lowerEps D hp ε-bufferEta D hp hq ε := buf.strip_left
    linarith
  have hdb : (k).middle.c₂+(k).middle.η/2≤b := by
    change g q-CC.cone.data.ν+bufferEta D hp hq ε/2≤b
    rw [CC.cone.nu_eq]
    have H : g q-upperEps D hq ε+bufferEta D hp hq ε<b := buf.strip_right
    linarith
  have hslab := NativeCompactGradientSlab.isCompact_heightSlab D hg hac hdb
  exact ((k).middle.isCompact_carrier hg hslab).inter_right (isClosed_Icc.preimage hg.continuous)

/-- Exact transverse width on the original closed middle carrier. -/
theorem norm_sq_le {x : CappedCylinder (U:Set P)} (hx : x∈(k).middle.carrier) :
    ‖(k).middle.ζ x‖^2≤(k).middle.δ'^2 := by
  have hxT := ((k).middle.carrier_subset_orientedTube hg hx).1
  obtain ⟨y,hy,hyx⟩ := hx.2
  have hyrm := CancelMiddleTube.morseNorm_lt_rm_of_mem_qTubeCoordinates hq (k).middle.hkq
    (k).middle.hwidth hy
  have hw : nativeTransverseCoordinates F hq (k).middle.c₂ x=y := by
    unfold nativeTransverseCoordinates
    change (D.chart q hq).χ.symm (F.π (k).middle.c₂ x)=y
    change (D.chart q hq).χ y=F.π (k).middle.c₂ x at hyx
    rw [←hyx,(D.chart q hq).χ.left_inv
      ((D.chart q hq).hsrc y (hyrm.le.trans (D.hrm q hq).2))]
  have hs := TransverseField.normSq_negPart_w F hq hg (k).middle.hc₂ (k).middle.hreg
    (k).middle.hc₂ab hxT
  have hR := hy.1
  change morseNorm 5 y^2≤2*(k).middle.δ'^2+2*(k).middle.ν at hR
  rw [←hw,morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk,hs] at hR
  change ‖(k).middle.ζ x‖^2+2*(k).middle.ν+‖(k).middle.ζ x‖^2≤_ at hR
  linarith

/-- Along any actual same-S Flow, every point of the actual compact middle
set leaves it in finite nonnegative time. The two rates are derived internally. -/
theorem middle_exit (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hcurve : ∀x,IsMIntegralCurve (fun t=>Φ t x) (k).field) :
    ∀x∈(k).middle.carrier ∩ g ⁻¹' Icc (k).middle.lo₂ (k).middle.hi₁,
      ∃t:ℝ,0≤t ∧ Φ t x∉(k).middle.carrier ∩ g ⁻¹' Icc (k).middle.lo₂ (k).middle.hi₁ := by
  let M := (k).middle.carrier ∩ g ⁻¹' Icc (k).middle.lo₂ (k).middle.hi₁
  let R : CappedCylinder (U:Set P)→ℝ := fun x=>‖(k).middle.ζ x‖^2
  let L₂ : CappedCylinder (U:Set P)→ℝ := fun x=>(1-2*R x/(k).middle.δ'^2)*g x
  let Z : Set (CappedCylinder (U:Set P)) := {x | R x=0 ∨ R x=(k).middle.δ'^2}
  have hc : ContinuousOn R M := by
    have hz := (TransverseField.contMDiffOn_ζ F hq hg ((k).middle.c₁-(k).middle.η)
      ((k).middle.c₂+(k).middle.η) (k).middle.c₂).continuousOn
    exact (hz.mono (fun x hx=>((k).middle.carrier_subset_orientedTube hg hx.1).1)).norm.pow 2
  have hL₂ : ContinuousOn L₂ M :=
    (continuousOn_const.sub ((continuousOn_const.mul hc).div_const _)).mul hg.continuous.continuousOn
  have hlam : 0<(k).middle.lam := CC.middleParameters_lam_pos hg hε hchart hlt
  have hδ : (k).middle.δ'≠0 := (k).middle.δ'_pos.ne'
  apply FlowCompactLyapunov.exists_exit_of_lyapunov_pair Φ
    (compact_middle D F hp hq hg hε hchart hlt CC) hc hL₂ (Z:=Z)
  · intro x hx
    have ht := (k).middle.carrier_subset_orientedTube hg hx.1
    obtain ⟨_,hR⟩ := NativeMiddleNewFlowDerivatives.rates D F hp hq hg hε hchart hlt CC
      Φ hcurve ht hx.2.1 hx.2.2
    refine ⟨-(4*((k).middle.lam*(k).middle.β' x))*R x,?_,hR,?_⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (mul_nonneg (by norm_num) (mul_nonneg hlam.le ((k).middle.β'_nonneg x)))) (sq_nonneg _)
    · intro hz
      rcases mul_eq_zero.1 hz with hz | hz
      · have hb : (k).middle.β' x=0 := by
          have hh := neg_eq_zero.mp hz
          exact (mul_eq_zero.1 ((mul_eq_zero.1 hh).resolve_left (by norm_num))).resolve_left hlam.ne'
        have hlarge := (cut_eq_zero_iff (k).middle.two_sq_lt_δ').mp hb
        exact Or.inr (le_antisymm (norm_sq_le D F hp hq hg hε hchart hlt CC hx.1) hlarge)
      · exact Or.inl hz
  · intro x hx
    have ht := (k).middle.carrier_subset_orientedTube hg hx.1.1
    obtain ⟨hgx,hRx⟩ := NativeMiddleNewFlowDerivatives.rates D F hp hq hg hε hchart hlt CC
      Φ hcurve ht hx.1.2.1 hx.1.2.2
    have hs := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      ((hRx.const_mul 2).div_const ((k).middle.δ'^2))).mul hgx
    have hs' : HasDerivAt (fun t=>L₂ (Φ t x))
        ((0-2*(-(4*((k).middle.lam*(k).middle.β' x))*R x)/(k).middle.δ'^2)*g x+
          (1-2*R x/(k).middle.δ'^2)*(-1+2*(k).middle.β x)) 0 := by
      convert! hs using 1
      simp only [R,Pi.sub_apply,Φ.map_zero_apply]
    refine ⟨1,by norm_num,?_⟩
    rcases hx.2 with hz | hz
    · have hb : (k).middle.β x=1 :=
        cut_eq_one (k).middle.δ_sq_lt_two (by change R x≤(k).middle.δ^2; rw [hz];positivity)
      simpa only [hz,hb,mul_zero,zero_div,sub_zero,zero_mul,zero_add,one_mul,
        show (-1+2*(1:ℝ))=1 by norm_num] using hs' 
    · have hb : (k).middle.β x=0 :=
        cut_eq_zero (k).middle.δ_sq_lt_two (by change (2*(k).middle.δ)^2≤R x;rw [hz];exact (k).middle.two_sq_lt_δ'.le)
      have hb' : (k).middle.β' x=0 :=
        cut_eq_zero (k).middle.two_sq_lt_δ' (by change (k).middle.δ'^2≤R x;rw [hz])
      have he : (0-2*(-(4*((k).middle.lam*(k).middle.β' x))*R x)/(k).middle.δ'^2)*g x+
          (1-2*R x/(k).middle.δ'^2)*(-1+2*(k).middle.β x)=1 := by
        rw [hz,hb,hb']
        field_simp
        ring
      rwa [he] at hs' 

/-- Produce the actual same-k flow internally, then discharge its actual
middle finite-exit conclusion. This is precisely the frozen raw target. -/
theorem nativeMiddleNewFlowEscapeTarget_proof :
    NativeMiddleNewFlowEscapeTargets.nativeMiddleNewFlowEscapeTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq hg ε hε hchart hlt C K
  let CC : CanonicalFullCancelConsts D F hp hq ε := ⟨C,K⟩
  obtain ⟨Φ,hcurve,hsm,_⟩ := NativeCancelFlowLaws.exists_canonical_field_flow
    D F hp hq hg hε hchart hlt CC
  exact ⟨Φ,hcurve,hsm,middle_exit D F hp hq hg hε hchart hlt CC Φ hcurve⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowEscape
