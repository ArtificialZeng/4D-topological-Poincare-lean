import B2CReadyActiveCutoffR3
import B2CBandedOrderR3

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts Section10Skeleton
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {A : AdmissibleInputR3 D}

/-- The remaining geometric input for sided chunks is the initial normalized
two-point strip, with room for its chart images and its exact active-band
field match. General position and the localized cutoff follow downstream. -/
structure B2CActivePairWindow (S : AdmissibleState A) (p q : W U) where
  a : ℝ
  b : ℝ
  crit : Finset (W U)
  strip : GradientLikeStrip fiveModel S.val.f a b crit
  band : B2CActiveStripBand A S.val strip
  exact_critical : ∀ x, x ∈ crit ↔ S.val.f x ∈ Ioo a b ∧
    IsCriticalPointAt nativeModel S.val.f x
  pair_only : ∀ x ∈ crit, x = p ∨ x = q
  p_mem : p ∈ crit
  q_mem : q ∈ crit
  chart_room : ∀ x hx, (strip.chart x hx).χ '' Metric.ball 0 (strip.chart x hx).R' ⊆
    bandOrderingRoom D
  tangency : NativeFlow.TangentToEnds U (toNativeField strip.V)

def B2CActivePairWindowSupply (A : AdmissibleInputR3 D) : Prop :=
  ∀ (S : AdmissibleState A), InjOn S.val.f (Crit S.val) →
    ∀ p q, (p,q) ∈ B2CInversions S.val →
      (∀ x ∈ Crit S.val, S.val.f x ∉ Ioo (S.val.f p) (S.val.f q)) →
      Nonempty (B2CActivePairWindow S p q)

variable [SigmaCompactSpace (W U)]

theorem chunk_cutoff_of_active_pair_window {S : AdmissibleState A} {p q : W U}
    (hinv : (p,q) ∈ B2CInversions S.val) (Wn : B2CActivePairWindow S p q) :
    ∃ C : B2CChunkTrajectoryCutoff S.val p q, A.δ < C.a ∧ C.b < 1 - A.δ := by
  let g := S.val.f
  let G₀ := Wn.strip
  let crit := Wn.crit
  have hcrit := Wn.exact_critical
  have hpc := Wn.p_mem
  have hqc := Wn.q_mem
  have hpair := Wn.pair_only
  have hlt : g p < g q := hinv.2.2.1
  have hpq : p ≠ q := fun h => (lt_irrefl _) (h ▸ hlt)
  have hqp : q ≠ p := hpq.symm
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.val.smooth
  have hrmp₀:=G₀.rm_pos p hpc
  have hrmq₀:=G₀.rm_pos q hqc
  let ε:ℝ := min (min (G₀.rm p hpc^2/25) (G₀.rm q hqc^2/25)) ((g q-g p)/10)
  have hε:0<ε := by dsimp [ε];refine lt_min (lt_min ?_ ?_) ?_ <;> positivity
  have hεRp:ε≤G₀.rm p hpc^2/25 := (min_le_left _ _).trans (min_le_left _ _)
  have hεRq:ε≤G₀.rm q hqc^2/25 := (min_le_left _ _).trans (min_le_right _ _)
  have hεpq:ε≤(g q-g p)/10 := min_le_right _ _
  let r₁:ℝ := min (min (G₀.chart p hpc).r₀ (G₀.chart q hqc).r₀) (Real.sqrt ε)
  have hr₁:0<r₁ := lt_min (lt_min (G₀.chart p hpc).hr₀ (G₀.chart q hqc).hr₀) (Real.sqrt_pos.mpr hε)
  have hle₁:r₁≤(G₀.chart p hpc).r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂:r₁≤(G₀.chart q hqc).r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₁ε:r₁^2≤ε := by
    calc r₁^2≤Real.sqrt ε^2 := pow_le_pow_left₀ hr₁.le (min_le_right _ _) 2
         _=ε := Real.sq_sqrt hε.le
  let G:=shrink₂ (D:=G₀) hg5 hpc hqc hqp hr₁ hle₁ hr₁ hle₂
  have hχ:∀r hr,(G.chart r hr).χ=(G₀.chart r hr).χ := fun _ _=>rfl
  have hR':∀r hr,(G.chart r hr).R'=(G₀.chart r hr).R' := fun _ _=>rfl
  have hGr₀p:(G.chart p hpc).r₀=r₁ := shrink₂_r₀_p _ _ _ _ _ _ _ _
  have hGr₀q:(G.chart q hqc).r₀=r₁ := shrink₂_r₀_q _ _ _ _ _ _ _ _
  have hGrm:G.rm=G₀.rm := rfl
  have hRoom (x : W U) (hx : x ∈ crit) :
      (G.chart x hx).χ '' Metric.ball 0 (G.chart x hx).R' ⊆ bandOrderingRoom D := by
    rw [hχ,hR']
    exact Wn.chart_room x hx
  have htan : NativeFlow.TangentToEnds U (toNativeField G.V) := by
    intro x hx
    have hbdy : x ∈ nativeModel.boundary (W U) := by
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact hx
    have hout (r) (hr : r ∈ crit) :
        x ∉ (G₀.chart r hr).χ '' Metric.ball 0 (G₀.chart r hr).R' := fun hm =>
      (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (Wn.chart_room r hr hm).2 hbdy
    have heq : G.V x = G₀.V x :=
      shrink₂_V_of_notMem hg5 hpc hqc hqp hr₁ hle₁ hr₁ hle₂ (hout p hpc) (hout q hqc)
    rw [show toNativeField G.V x = toNativeField G₀.V x from
      congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) heq]
    exact Wn.tangency x hx
  have B : B2CActiveStripBand A S.val G := by
    refine ⟨Wn.band.a_in,Wn.band.b_in,?_,active_defect_inside_of_chart_room hRoom⟩
    intro x hx hwin
    have hNP : x ∉ (G₀.chart p hpc).χ '' Metric.ball 0 (G₀.chart p hpc).R' :=
      fun h => (Wn.chart_room p hpc h).1.2 hx.1
    have hNQ : x ∉ (G₀.chart q hqc).χ '' Metric.ball 0 (G₀.chart q hqc).R' :=
      fun h => (Wn.chart_room q hqc h).1.2 hx.1
    rw [shrink₂_V_of_notMem hg5 hpc hqc hqp hr₁ hle₁ hr₁ hle₂ hNP hNQ]
    exact Wn.band.fixed x hx hwin
  obtain ⟨F⟩ := exists_relative_gradient_flow G htan
  have hr₀p:(G.chart p hpc).r₀^2<2*ε := by rw [hGr₀p];linarith
  have hr₀q:(G.chart q hqc).r₀^2<2*ε := by rw [hGr₀q];linarith
  have hrmp:24*ε<G.rm p hpc^2 := by rw [hGrm];linarith
  have hrmq:4*ε<G.rm q hqc^2 := by rw [hGrm];linarith
  let c:ℝ := (g p+8*ε+(g q-ε))/2
  have hc:g p+8*ε<c := by dsimp [c];linarith
  have hcq':c<g q-ε := by dsimp [c];linarith
  obtain ⟨C,ha,hb⟩ := chunk_cutoff_of_ready_active_strip A F B hRoom
    hcrit htan hpc hqc hpq hpair hinv.2.2.2 hε hr₀p hr₀q hrmp hrmq hc hcq'
  exact ⟨C,ha.symm ▸ B.a_in,hb.symm ▸ B.b_in⟩

theorem b2s2R3_of_active_pair_windows (win : B2CActivePairWindowSupply A) : B2S2R3 A := by
  apply b2s2R3_of_chunk_cutoffs A
  intro S hs p q hinv hadj
  obtain ⟨Wn⟩ := win S hs p q hinv hadj
  exact chunk_cutoff_of_active_pair_window hinv Wn

end Poincare4D.B2S
