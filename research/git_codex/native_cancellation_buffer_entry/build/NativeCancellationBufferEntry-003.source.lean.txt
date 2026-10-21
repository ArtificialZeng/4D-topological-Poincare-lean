import NativeCancellationBuffers
import NativeGoodPairScale
import NativeIndexZeroBasinLevelEntry
import NativeBridgeArmGeometry

/-! The actual q arm at the DS184 upper buffer reaches the actual p model
ball at the DS184 lower buffer. The two buffer scales need not be equal.
All buffers and the entry coordinates are produced from the original D/F
and good pair; no flow-entry certificate or transition derivative is input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.CancellationBufferEntry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CancellationBufferTargets
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Produce the raw level-transition geometry at the actual, generally
unequal DS184 buffer levels. The q point is the chosen actual native arm. -/
theorem exists_native_buffer_level_entry
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε) (hgood : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) :
    let rp := (D.chart p hp).r₀
    let rq := (D.chart q hq).r₀
    let ε₁ := (rp^2/2+ε)/2
    let ε₂ := (rq^2/2+ε)/2
    let c₁ := g p+ε₁
    let c₂ := g q-ε₂
    let η := min (ε₁-rp^2/2) (ε₂-rq^2/2)/2
    let ρa := (2*rp+Real.sqrt (2*ε₁))/3
    let ρb := (rp+2*Real.sqrt (2*ε₁))/3
    let ua := (2*rq+Real.sqrt (2*ε₂))/3
    let ub := (rq+2*Real.sqrt (2*ε₂))/3
    let m := 2/rp+2/rq+1
    NativeCancellationBuffers (ε := ε) D F hg hp hq rp rq ε₁ ε₂ c₁ c₂ η ρa ρb ua ub m ∧
    0<ε₁ ∧ 0<ε₂ ∧
    (c₁-η<c₁ ∧ c₁<c₂ ∧ c₂<c₂+η) ∧ c₁∈Ioo a b ∧ c₂∈Ioo a b ∧
    (g ⁻¹' Ioo (c₁-η) (c₂+η) ⊆ F.regularFlowDomain c₂) ∧
    ∃ _hkp : (D.chart p hp).k=0, ∃ hk : (D.chart q hq).k=1, ∃ i : Fin 2,
      let u₀ := NativeBridgeArmGeometry.armPt (D.chart q hq) hk ε₂ i
      ∃ y₀ : Fin 5→ℝ,
        morseNorm 5 u₀<D.rm q hq ∧ posPart (D.chart q hq).hk u₀=0 ∧
        morseNorm 5 u₀^2=2*ε₂ ∧ morseNorm 5 y₀<D.rm p hp ∧
        morseNorm 5 y₀^2=2*ε₁ ∧
        F.flow (c₂-c₁) ((D.chart q hq).χ u₀)=(D.chart p hp).χ y₀ ∧
        (D.chart q hq).χ u₀∈F.indexZeroBasin p hp ∧
        (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk ε₂ (i+1))∉
          F.indexZeroBasin p hp ∧
        g ((D.chart q hq).χ u₀)=c₂ ∧
        (∀ s∈Icc 0 (c₂-c₁), g (F.flow s ((D.chart q hq).χ u₀))=c₂-s) ∧
        u₀≠0 ∧ y₀≠0 := by
  dsimp only
  let rp := (D.chart p hp).r₀
  let rq := (D.chart q hq).r₀
  let ε₁ := (rp^2/2+ε)/2
  let ε₂ := (rq^2/2+ε)/2
  let c₁ := g p+ε₁
  let c₂ := g q-ε₂
  let η := min (ε₁-rp^2/2) (ε₂-rq^2/2)/2
  let ρa := (2*rp+Real.sqrt (2*ε₁))/3
  let ρb := (rp+2*Real.sqrt (2*ε₁))/3
  let ua := (2*rq+Real.sqrt (2*ε₂))/3
  let ub := (rq+2*Real.sqrt (2*ε₂))/3
  let m := 2/rp+2/rq+1
  have B : NativeCancellationBuffers (ε := ε) D F hg hp hq rp rq ε₁ ε₂ c₁ c₂ η ρa ρb ua ub m :=
    nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have hc₁ : c₁∈Ioo a b := ⟨by linarith [B.strip_left, B.eta_pos],
    by linarith [B.strip_right, B.eta_pos, B.c_lt]⟩
  have hc₂ : c₂∈Ioo a b := ⟨by linarith [hc₁.1, B.c_lt],
    by linarith [B.strip_right, B.eta_pos]⟩
  refine ⟨B, B.eps_left.2.2, B.eps_right.2.2,
    ⟨by change c₁-η<c₁; linarith [B.eta_pos], B.c_lt,
      by change c₂<c₂+η; linarith [B.eta_pos]⟩, hc₁, hc₂,
    (fun x hx => B.tube_flow_domain ⟨hx.1.le,hx.2.le⟩), ?_⟩
  have hrmq : 2*ε<D.rm q hq^2 := by linarith [(hchart q hq).2]
  have hgood₂ := F.nativeGoodPairAt_of_le hg B.eps_right.2.2 B.eps_right.2.1.le hrmq hgood
  obtain ⟨hkp, hk, i, hi, hi'⟩ := hgood₂
  refine ⟨hkp, hk, i, ?_⟩
  let u₀ := NativeBridgeArmGeometry.armPt (D.chart q hq) hk ε₂ i
  let z₀ := (D.chart q hq).χ u₀
  have huS : u₀∈(D.chart q hq).leftModelSphere ε₂ :=
    NativeBridgeArmGeometry.armPt_mem_leftModelSphere _ hk B.eps_right.2.2.le i
  have huSq : morseNorm 5 u₀^2=2*ε₂ := by
    rw [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk, huS.1, norm_zero, huS.2]
    ring
  have hurm : morseNorm 5 u₀<D.rm q hq := by
    apply lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le
    rw [huSq]
    linarith [B.eps_right.2.1, (hchart q hq).2]
  have hRq : 2*ε₂≤(D.chart q hq).R^2 := by
    have h := pow_le_pow_left₀ (D.rm_pos q hq).le (D.hrm q hq).2 2
    linarith [B.eps_right.2.1, (hchart q hq).2]
  have hz₀ : g z₀=c₂ := (D.chart q hq).f_chart_of_mem_leftModelSphere hRq huS
  have hT : 0<c₂-c₁ := sub_pos.mpr B.c_lt
  have hcsub : c₂-(c₂-c₁)=c₁ := by ring
  have hlev : ∀ s∈Icc 0 (c₂-c₁), g (F.flow s z₀)=c₂-s := by
    have h := F.f_flow_eq_sub_of_levels hg (x := z₀) (T := c₂-c₁)
      (by rw [hz₀]; exact ⟨hc₂.1.le,hc₂.2.le⟩)
      (by rw [hz₀,hcsub]; exact ⟨hc₁.1.le,hc₁.2.le⟩)
      (by
        intro y hy r hr hmem
        have hy' : g y∈Icc (c₁-η) (c₂+η) := by
          rw [hz₀, hcsub, uIcc_of_ge B.c_lt.le] at hy
          constructor <;> linarith [hy.1, hy.2, B.eta_pos]
        apply B.avoid_closed_ball y hy' r hr
        obtain ⟨w, hw, hwy⟩ := hmem
        exact ⟨w, (show morseNorm 5 w<(D.chart r hr).r₀ from hw).le, hwy⟩)
    intro s hs
    rw [h s (by rw [uIcc_of_le hT.le]; exact hs), hz₀]
  have hgT : g (F.flow (c₂-c₁) z₀)=c₁ := by
    rw [hlev _ (right_mem_Icc.2 hT.le)]
    ring
  have hzT : F.flow (c₂-c₁) z₀∈F.indexZeroBasin p hp :=
    (F.flow_mem_indexZeroBasin_iff hkp _).2 hi
  obtain ⟨y₀, hy₀, hyeq⟩ := F.mem_modelBall_of_mem_indexZeroBasin hg hkp hzT (by
    rw [hgT]
    change 2*(g p+ε₁-g p)<D.rm p hp^2
    linarith [B.eps_left.2.1, (hchart p hp).2])
  have hneg : negPart (D.chart p hp).hk y₀=0 := by
    ext j
    have := j.isLt
    omega
  have hgy : g ((D.chart p hp).χ y₀)=g p+morseNorm 5 y₀^2/2 := by
    rw [(D.chart p hp).hnorm y₀ (hy₀.le.trans (D.hrm p hp).2), morseNormalForm_split,
      morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk, hneg, norm_zero]
    ring
  have hySq : morseNorm 5 y₀^2=2*ε₁ := by
    rw [hyeq, hgT] at hgy
    change c₁=g p+morseNorm 5 y₀^2/2 at hgy
    change g p+ε₁=g p+morseNorm 5 y₀^2/2 at hgy
    linarith
  have hune : u₀≠0 := by
    intro h
    rw [h, morseNorm_zero] at huSq
    norm_num at huSq
    linarith [B.eps_right.2.2]
  have hyne : y₀≠0 := by
    intro h
    rw [h, morseNorm_zero] at hySq
    norm_num at hySq
    linarith [B.eps_left.2.2]
  exact ⟨y₀, hurm, huS.1, huSq, hy₀, hySq, hyeq.symm, hi, hi', hz₀, hlev, hune, hyne⟩

end Poincare4D.NativeRelativeCriticalSwap.CancellationBufferEntry
