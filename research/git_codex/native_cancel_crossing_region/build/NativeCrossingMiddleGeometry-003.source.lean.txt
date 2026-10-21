import NativeCrossingLyapunov
import NativeIndexZeroBasinLevelEntry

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

local notation "Y" => pChartTransition F hp hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀
local notation "H" => flowedTransitionSheet F hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀

include hg hε hchart hlt K

theorem flowedSheet_zeta_of_oriented {x : CappedCylinder (U:Set P)} (hx : x∈(k).middle.orientedTube) :
    H ((k).middle.ζ x)=F.flow (g x-(g p+C.data.γ)) x :=
  CancelHdB.flowedSheet_ζ F hq hg C.data.hν rfl (k).middle.hreg (k).middle.hc₂ab
    C.data.hkq C.data.u_pure C.data.u_sq C.sigma_forward hx.1 hx.2

theorem sheet_eq_pDefect {x : CappedCylinder (U:Set P)} (hx : x∈pBall C)
    (hT : x∈(k).middle.orientedTube) (hv : ‖(k).middle.ζ x‖<G.δ'') :
    sheetAxialDefect C ((k).middle.ζ x)=CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm x) := by
  have hH := flowedSheet_zeta_of_oriented D F hg hp hq hε hchart hlt C K hT
  have hHp := (G.hHσ ((k).middle.ζ x) hv).2.1
  obtain ⟨y,hy,rfl⟩ := hx
  have hyrm := (k).norm_lt_rm_of_sq_lt_three_ε hp hy
  rw [CancelHdB.chart_p_symm_eq hp hyrm]
  change CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm
    (H ((k).middle.ζ ((D.chart p hp).χ y))))=CancelModel.axialDefect C.e₁ y
  rcases le_or_gt (g p+C.data.γ) (g ((D.chart p hp).χ y)) with hc | hc
  · obtain ⟨l,hl0,hl1,hl⟩ := IndexZeroFlowRay.native_flow_ray_of_index_zero F hp C.data.hkp hyrm
      (t:=g ((D.chart p hp).χ y)-(g p+C.data.γ)) (by linarith)
    have hly : morseNorm 5 (l • y)<D.rm p hp := by
      rw [CancelHdB.morseNorm_smul_pos hl0]
      exact (mul_le_of_le_one_left (ModelField.morseNorm_nonneg y) hl1).trans_lt hyrm
    rw [hH,hl,CancelHdB.chart_p_symm_eq hp hly,CancelModel.axialDefect_smul C.e₁ hl0]
  · obtain ⟨z,hz,hχz⟩ := hHp
    have hzrm := (k).norm_lt_rm_of_sq_lt_three_ε hp hz
    have hback : F.flow ((g p+C.data.γ)-g ((D.chart p hp).χ y)) ((D.chart p hp).χ z)=
        (D.chart p hp).χ y := by
      rw [hχz,hH,F.add,show g ((D.chart p hp).χ y)-(g p+C.data.γ)+
        ((g p+C.data.γ)-g ((D.chart p hp).χ y))=0 by ring,F.flow_zero]
    obtain ⟨l,hl0,hl1,hl⟩ := IndexZeroFlowRay.native_flow_ray_of_index_zero F hp C.data.hkp hzrm
      (t:=(g p+C.data.γ)-g ((D.chart p hp).χ y)) (by linarith)
    have hlz : morseNorm 5 (l • z)<D.rm p hp := by
      rw [CancelHdB.morseNorm_smul_pos hl0]
      exact (mul_le_of_le_one_left (ModelField.morseNorm_nonneg z) hl1).trans_lt hzrm
    have heq : y=l • z := CancelHdB.chart_p_injective hp hyrm hlz (by rw [←hback,hl])
    rw [←hχz,CancelHdB.chart_p_symm_eq hp hzrm,heq,CancelModel.axialDefect_smul C.e₁ hl0]

include G in
theorem carrier_subset_basin : (k).middle.carrier⊆F.indexZeroBasin p hp := by
  intro x hx
  have ht := (k).middle.carrier_subset_orientedTube hg hx
  have hn := (NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
    D F hq (k).middle hg x ht).mp hx
  have hv : ‖(k).middle.ζ x‖<G.δ'' := hn.2.trans_lt G.hδ'δ''
  have hHp := (G.hHσ ((k).middle.ζ x) hv).2.1
  have hH := flowedSheet_zeta_of_oriented D F hg hp hq hε hchart hlt C K ht
  have hbas : H ((k).middle.ζ x)∈F.indexZeroBasin p hp := by
    refine ⟨0,le_rfl,?_⟩
    rw [F.flow_zero]
    obtain ⟨y,hy,hχ⟩ := hHp
    exact ⟨y,(k).norm_lt_rm_of_sq_lt_three_ε hp hy,hχ⟩
  rw [hH] at hbas
  exact (F.flow_mem_indexZeroBasin_iff C.data.hkp _).mp hbas

theorem rhoB_sq : C.data.ρB^2=2*C.data.γ+bufferEta D hp hq ε/2 := by
  rw [C.rhoB_eq,C.gamma_eq,rhoB,Real.sq_sqrt]
  have hγ : 0<lowerEps D hp ε := by rw [←C.gamma_eq];exact C.data.hγ
  have hη : 0<bufferEta D hp hq ε := (k).middle.hη
  positivity

include G in
theorem carrier_low_closedBall {x : CappedCylinder (U:Set P)} (hx : x∈(k).middle.carrier)
    (hf : g x≤(k).middle.lo₂) : x∈NativePFirstAxialEntryTargets.pClosedBall C := by
  have hbas := carrier_subset_basin D F hg hp hq hε hchart hlt C K G hx
  have hB := rhoB_sq D F hg hp hq hε hchart hlt C K
  have hB3 := PInnerAngularExit.rhoB_sq_lt_three C hε hchart
  have hgz : 2*(g x-g p)<D.rm p hp^2 := by
    change g x≤g p+C.data.γ+bufferEta D hp hq ε/4 at hf
    linarith [(hchart p hp).2]
  obtain ⟨y,hy,rfl⟩ := F.mem_modelBall_of_mem_indexZeroBasin hg C.data.hkp hbas hgz
  have hform := LevelTransition.index_zero_level (hkp:=C.data.hkp) hp (hy.le.trans (D.hrm p hp).2)
  have hN : morseNorm 5 y^2≤C.data.ρB^2 := by
    change g ((D.chart p hp).χ y)≤g p+C.data.γ+bufferEta D hp hq ε/4 at hf
    linarith
  exact ⟨y,(pow_le_pow_iff_left₀ (ModelField.morseNorm_nonneg _) (C.data.rhoA_pos.trans_le (C.data.base_bounds.1.trans C.data.base_bounds.2)).le two_ne_zero).mp hN,rfl⟩

include G in
theorem middle_lo₂_annulus {ρs : ℝ} (hsB : ρs<C.data.ρB) {x : CappedCylinder (U:Set P)}
    (hx : x∈middle C K hg hε hchart hlt) (hf : g x=(k).middle.lo₂) :
    x∈pClosedAnnulus C ρs := by
  have hb := carrier_low_closedBall D F hg hp hq hε hchart hlt C K G hx.1 hf.le
  obtain ⟨y,hy,rfl⟩ := hb
  have hform := LevelTransition.index_zero_level (hkp:=C.data.hkp) hp
    (hy.trans (C.data.right.le.trans (D.hrm p hp).2))
  have hB := rhoB_sq D F hg hp hq hε hchart hlt C K
  have hN : morseNorm 5 y^2=C.data.ρB^2 := by
    change g ((D.chart p hp).χ y)=g p+C.data.γ+bufferEta D hp hq ε/4 at hf
    linarith
  have he := (pow_left_inj₀ (ModelField.morseNorm_nonneg _) (C.data.rhoA_pos.trans_le (C.data.base_bounds.1.trans C.data.base_bounds.2)).le two_ne_zero).mp hN
  exact ⟨y,⟨by rw [he];exact hsB.le,hy⟩,rfl⟩

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
