import B2CCompactWindowCutoffR3
import B2CBandedMovesR3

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

variable {Z : RelTriad U} {D : BoundaryData Z} [SigmaCompactSpace (W U)]

/-- A compact full window lying in the actual room admits a native
two-point cutoff built using only this window. In particular the height
restrictions at the physical ends need not be Morse functions. -/
theorem chunk_cutoff_of_clear_compact_window (S : MorseState D)
    {a b : ℝ} (ha₀ : 0 ≤ a) (hb₁ : b ≤ 1)
    (hroom : S.f ⁻¹' Icc a b ⊆ originalCancellationRoom D)
    (hphys : ∀ x ∈ S.f ⁻¹' Icc a b, nativeModel.IsInteriorPoint x)
    (ha : ∀ x, S.f x = a → ¬ IsCriticalPointAt nativeModel S.f x)
    (hb : ∀ x, S.f x = b → ¬ IsCriticalPointAt nativeModel S.f x)
    {p q : W U} (hinv : (p,q) ∈ B2CInversions S)
    (hp : S.f p ∈ Ioo a b) (hq : S.f q ∈ Ioo a b)
    (hpair' : ∀ x ∈ Crit S, S.f x ∈ Ioo a b → x = p ∨ x = q) :
    ∃ C : B2CChunkTrajectoryCutoff S p q, C.a = a ∧ C.b = b := by
  let g := S.f
  have hK : IsCompact (g ⁻¹' Icc a b) := Z.compact.of_isClosed_subset
    (isClosed_Icc.preimage S.smooth.continuous) (hroom.trans (sdiff_subset.trans interior_subset))
  have hFin : {x | g x ∈ Icc a b ∧ IsCriticalPointAt nativeModel g x}.Finite :=
    S.critical.subset (fun x hx => ⟨interior_subset (hroom hx.1).1,hx.2⟩)
  obtain ⟨A⟩ := b2c_native_chart_background_of_compact_window S.smooth hK hFin ha hb
    (fun x hx h => S.nondegenerate x (interior_subset (hroom hx).1) h) hphys
  obtain ⟨G₀,hχ₀,htan₀,_⟩ := b2c_relative_gradient_strip_of_smooth_background S.smooth A
  let crit := A.crit
  have hcrit := A.critical
  have hint₀ (x : W U) (hx : x ∈ crit) (y : W U)
      (hy : y ∈ (G₀.chart x hx).χ '' Metric.ball 0 (G₀.chart x hx).R') :
      nativeModel.IsInteriorPoint y := by
    rw [(hχ₀ x hx).1,(hχ₀ x hx).2] at hy
    exact A.interior x hx y hy
  have hlt : g p < g q := hinv.2.2.1
  have hpq : p ≠ q := fun h => (lt_irrefl _) (h ▸ hlt)
  have hqp : q ≠ p := hpq.symm
  have hpc : p ∈ crit := (hcrit p).mpr ⟨hp,hinv.1.2⟩
  have hqc : q ∈ crit := (hcrit q).mpr ⟨hq,hinv.2.1.2⟩
  have hpair : ∀ x ∈ crit, x = p ∨ x = q := by
    intro x hx
    have hh := (hcrit x).mp hx
    exact hpair' x ⟨interior_subset (hroom (Ioo_subset_Icc_self hh.1)).1,hh.2⟩ hh.1
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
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
  have hint:∀r hr x,x∈(G.chart r hr).χ '' Metric.ball 0 (G.chart r hr).R'→nativeModel.IsInteriorPoint x := by
    intro r hr x hx;rw [hχ,hR'] at hx;exact hint₀ r hr x hx
  have htan:NativeFlow.TangentToEnds U (toNativeField G.V) := by
    intro x hx
    have hbdy:x∈nativeModel.boundary (CappedCylinder (U:Set P)) := by
      rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U];exact hx
    have hout (r) (hr:r∈crit):x∉(G₀.chart r hr).χ '' Metric.ball 0 (G₀.chart r hr).R' := by
      intro hm;exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hint₀ r hr x hm) hbdy
    have heq:G.V x=G₀.V x := shrink₂_V_of_notMem hg5 hpc hqc hqp hr₁ hle₁ hr₁ hle₂ (hout p hpc) (hout q hqc)
    have hn:=congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) heq
    rw [show toNativeField G.V x=toNativeField G₀.V x from hn]
    exact htan₀ x hx
  obtain ⟨F⟩ := exists_relative_gradient_flow G htan
  have hr₀p:(G.chart p hpc).r₀^2<2*ε := by rw [hGr₀p];linarith
  have hr₀q:(G.chart q hqc).r₀^2<2*ε := by rw [hGr₀q];linarith
  have hrmp:24*ε<G.rm p hpc^2 := by rw [hGrm];linarith
  have hrmq:4*ε<G.rm q hqc^2 := by rw [hGrm];linarith
  let c:ℝ := (g p+8*ε+(g q-ε))/2
  have hc:g p+8*ε<c := by dsimp [c];linarith
  have hcq':c<g q-ε := by dsimp [c];linarith
  obtain ⟨G',μ,hμ,hμ01,hμV,hμp,hμq,_⟩ := b2c_native_pair_cutoff_of_ready_window S.smooth
    F hcrit htan hint hpc hqc hpq hpair hinv.2.2.2 hε hr₀p hr₀q hrmp hrmq hc hcq'
  refine ⟨{
    a := a
    b := b
    a_nonneg := ha₀
    b_le_one := hb₁
    hp := hp
    hq := hq
    pair_only := hpair'
    cutoff := μ
    smooth := hμ
    unit_interval := hμ01
    regular_descent := ?_
    lower_germ := ?_
    upper_germ := ?_
    excluded_germ := ?_
  },rfl,rfl⟩
  · intro x hx hxw hxreg
    refine ⟨G'.V x,G'.neg x (Ioo_subset_Icc_self hxw) ?_,hμV x hxw⟩
    exact fun h => hxreg ⟨hx,((hcrit x).mp h).2⟩
  · filter_upwards [(G'.isOpen_smallBall p hpc).mem_nhds (G'.p_mem_smallBall p hpc)] with y hy
    exact hμp y hy
  · filter_upwards [(G'.isOpen_smallBall q hqc).mem_nhds (G'.p_mem_smallBall q hqc)] with y hy
    exact hμq y hy
  · intro x hx hb
    exact False.elim (hx.elim (fun h => h (hroom (Ioo_subset_Icc_self hb)))
      (fun h => h (hphys x (Ioo_subset_Icc_self hb))))

end Poincare4D.B2S
