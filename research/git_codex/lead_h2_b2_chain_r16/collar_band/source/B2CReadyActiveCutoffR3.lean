import B2CBandedMovesR3
import B2CActiveProjectionR3
import B2CExcludedTrajectoryCutoffR3
import NativeTwoPointRearrangement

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
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The actual rate-defect is contained in the actual closed small balls.
Keeping the whole chart images in the room suffices for its clearance. -/
theorem active_defect_inside_of_chart_room
    {G : GradientLikeStrip fiveModel S.f a b crit}
    (hChart : ∀ p hp, (G.chart p hp).χ '' Metric.ball 0 (G.chart p hp).R' ⊆ bandOrderingRoom D) :
    closure {x | S.f x ∈ Icc a b ∧ dfV fiveModel S.f G.V x ≠ -1} ⊆ originalCancellationRoom D := by
  have hsub : closure {x | S.f x ∈ Icc a b ∧ dfV fiveModel S.f G.V x ≠ -1} ⊆
      G.closedSmallBalls := by
    apply closure_minimal _ G.isClosed_closedSmallBalls
    intro x hx
    by_contra h
    exact hx.2 (G.unit x hx.1 (fun p hp hm =>
      G.notMem_closedSmallBalls_iff.mp h p hp (G.smallBall_subset_closedSmallBall p hp hm)))
  intro x hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hsub hx)
  exact (hChart p.val p.property (G.closedSmallBall_subset_image_ball p.val p.property hp)).1

/-- An actual normalized working strip with protected chart images produces
the two-point cutoff. The accepted general-position change retains the field
on the active collar and its section footprint gives the required room germ. -/
theorem chunk_cutoff_of_ready_active_strip
    [SigmaCompactSpace (W U)]
    (A : AdmissibleInputR3 D)
    {G : GradientLikeStrip fiveModel S.f a b crit} (F : RelativeGradientFlow G)
    (B : B2CActiveStripBand A S G)
    (hChart : ∀ p hp, (G.chart p hp).χ '' Metric.ball 0 (G.chart p hp).R' ⊆ bandOrderingRoom D)
    (hcrit : ∀ x, x ∈ crit ↔ S.f x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel S.f x)
    (htan : NativeFlow.TangentToEnds U (toNativeField G.V))
    {p q : W U} (hp : p ∈ crit) (hq : q ∈ crit) (hpq : p ≠ q)
    (hpair : ∀ x ∈ crit, x = p ∨ x = q)
    (hidx : morseIndex nativeModel S.f q < morseIndex nativeModel S.f p)
    {ε c : ℝ} (hε : 0 < ε)
    (hr₀p : (G.chart p hp).r₀ ^ 2 < 2 * ε) (hr₀q : (G.chart q hq).r₀ ^ 2 < 2 * ε)
    (hrmp : 24 * ε < G.rm p hp ^ 2) (hrmq : 4 * ε < G.rm q hq ^ 2)
    (hc : S.f p + 8 * ε < c) (hcq : c < S.f q - ε) :
    ∃ C : B2CChunkTrajectoryCutoff S p q, C.a = a ∧ C.b = b := by
  let g := S.f
  have hg := S.smooth
  have hint (p) (hp : p ∈ crit) (x)
      (hx : x ∈ (G.chart p hp).χ '' Metric.ball 0 (G.chart p hp).R') :
      nativeModel.IsInteriorPoint x := (hChart p hp hx).2
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hIndex (x) (hx : x ∈ crit) : morseIndex fiveModel g x = morseIndex nativeModel g x :=
    DifferentialGeometry.Morse.sigNeg_chartHessianAt_transContinuousLinearEquiv nativeModel
      fiveCoordinates hg (hint x hx x (G.chart x hx).p_mem_image_ball) ((hcrit x).mp hx).2
  have hidx5 : morseIndex fiveModel g q < morseIndex fiveModel g p := by
    rw [hIndex q hq,hIndex p hp]
    exact hidx
  have hlev := G.levels_avoid_pair hp hq hpair hr₀p.le hr₀q.le
  obtain ⟨G',F',_,hchart,_,hG'rmp,hG'rmne,hDiff,_,_,_,r',hr'0,hr'p,hr'q,hr'ε,hnocommon,_⟩ :=
    exists_native_gradient_generalPosition hg5 F htan hint hp hq hpq hidx5 hε
      hr₀p hr₀q hrmp hrmq hc hcq hlev
  have hpa := (G.f_mem_Ioo p hp).1
  have hqb := (G.f_mem_Ioo q hq).2
  have hG'r₀p:(G'.chart p hp).r₀^2<ε :=
    (pow_lt_pow_left₀ hr'p (G'.chart p hp).hr₀.le two_ne_zero).trans hr'ε
  have hG'r₀q:(G'.chart q hq).r₀^2<ε :=
    (pow_lt_pow_left₀ hr'q (G'.chart q hq).hr₀.le two_ne_zero).trans hr'ε
  have hG'rmq:G'.rm q hq=G.rm q hq := hG'rmne q hq hpq.symm
  have hε2:0<ε/2 := by positivity
  have hcab:c∈Ioo a b := ⟨by linarith,by linarith⟩
  have hlev' := G'.levels_avoid_pair hp hq hpair (ε:=ε/2) (by linarith) (by linarith)
  have hcU:∀p' hp',∀y∈G'.smallBall p' hp',g y≠c := by
    intro p' hp' y hy hyc
    exact hlev' y (by rw [hyc];constructor <;> linarith) p' hp' hy
  have hεr:∀p' hp',(G'.chart p' hp').r₀^2<2*(ε/2)∧8*(ε/2)<G'.rm p' hp'^2 := by
    intro p' hp'
    rcases hpair p' hp' with rfl|rfl
    · constructor
      · linarith
      · rw [hG'rmp];linarith
    · constructor
      · linarith
      · rw [hG'rmq];linarith
  have hcε : ∀ p' ∈ crit, (g p' < c → g p' + ε/2 < c) ∧
      (c < g p' → c < g p' - ε/2) := by
    intro p' hp';rcases hpair p' hp' with rfl|rfl
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  have hr':∀p' hp',(G'.chart p' hp').r₀<(fun _ _=>r':∀p∈crit,ℝ) p' hp' := by
    intro p' hp';rcases hpair p' hp' with rfl|rfl
    · exact hr'p
    · exact hr'q
  have hnocommon':∀p' hp' q' hq',p'∈({p}:Set (CappedCylinder (U:Set P)))→
      q'∈({q}:Set (CappedCylinder (U:Set P)))→
      ∀x∈(G'.chart p' hp').χ '' {y|morseNorm 5 y<r'},∀t,
        F'.flow t x∉(G'.chart q' hq').χ '' {y|morseNorm 5 y<r'} := by
    intro p' hp' q' hq' hpp hqq
    simp only [mem_singleton_iff] at hpp hqq
    subst p' q';exact hnocommon
  have hRoom' (r) (hr : r ∈ crit) (x)
      (hx : x ∈ (G'.chart r hr).χ '' Metric.ball 0 (G'.chart r hr).R') :
      x ∈ bandOrderingRoom D := by
    rw [(hchart r hr).1,(hchart r hr).2.2.2] at hx
    exact hChart r hr hx
  have B' : B2CActiveStripBand A S G' := by
    refine ⟨B.a_in,B.b_in,?_,active_defect_inside_of_chart_room (fun _ _ _ => hRoom' _ _ _)⟩
    intro x hx hwin
    rw [hDiff x
      (fun h => (hChart p hp h).1.2 hx.1)
      (fun h => (hChart q hq h).1.2 hx.1)]
    exact B.fixed x hx hwin
  have hE : IsClosed (bandOrderingRoom D)ᶜ := (bandOrderingRoom_open D).isClosed_compl
  have hThick (r) (hr : r ∈ crit) (hx : r ∈ ({q} : Set (W U))) :
      Disjoint (bandOrderingRoom D)ᶜ (F'.thick r hr (ε/2) c (G'.chart r hr).r₀) := by
    rw [mem_singleton_iff] at hx
    subst r
    have hR : 3 * (ε/2) ≤ (G'.chart q hr).R ^ 2 := by
      have hq₀ := pow_le_pow_left₀ (G'.rm_pos q hr).le (G'.hrm q hr).2 2
      linarith [(hεr q hr).2]
    have hS := upper_thick_in_band_ordering_room A F' B' hr (fun _ => hRoom' q hr _)
      hε2 hcab (by linarith) (hεr q hr).1.le hR
    exact disjoint_left.mpr (fun _ hy hy' => hy (hS hy'))
  obtain ⟨μ,hμ,hμ01,hμV,hμp,hμq,hμE⟩ := b2c_exists_native_cutoff_zero_on_excluded
    hg5 F' {p} {q} (bandOrderingRoom D)ᶜ hE
    (fun r hr => by rcases hpair r hr with rfl|rfl <;> simp)
    (fun r hrp hrq => by simp only [mem_singleton_iff] at hrp hrq; exact hpq (hrp.symm.trans hrq))
    hcab hcU hε2 hεr hcε (fun _ _=>r') hr' hnocommon'
    (fun x hx hxw => band_projection_of_excluded_point A F' B' (fun _ _ _ => hRoom' _ _ _) hcab hx hxw) hThick
  refine ⟨{
    a := a
    b := b
    a_nonneg := (A.δ_pos.trans B.a_in).le
    b_le_one := by linarith [A.δ_pos,B.b_in]
    hp := (hcrit p).mp hp |>.1
    hq := (hcrit q).mp hq |>.1
    pair_only := fun x hx h => hpair x ((hcrit x).mpr ⟨h,hx.2⟩)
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
  · filter_upwards [(G'.isOpen_smallBall p hp).mem_nhds (G'.p_mem_smallBall p hp)] with y hy
    exact hμp p hp rfl y hy
  · filter_upwards [(G'.isOpen_smallBall q hq).mem_nhds (G'.p_mem_smallBall q hq)] with y hy
    exact hμq q hq rfl y hy
  · intro x hx hwin
    exact hμE x (fun hm => hx.elim (fun h => h hm.1) (fun h => h hm.2)) hwin

end Poincare4D.B2S
