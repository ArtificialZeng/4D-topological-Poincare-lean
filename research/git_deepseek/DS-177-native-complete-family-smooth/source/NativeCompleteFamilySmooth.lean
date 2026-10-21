import NativeCompleteFlowContinuity

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeRegularSlabProduct
open ProperCobordism NativeFlow NativeBoundaryFlow
variable {P:Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

/-- The product model with corners of the time interval and the capped
cylinder. -/
local notation "J" => ModelWithCorners.prod (𝓘(ℝ,Euclidean4)) (𝓡∂ 1)
/-- The literal capped cylinder `W`. -/
local notation "W" => CappedCylinder (U:Set P)

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
/-- The actual complete native solution family is jointly `C∞` at arbitrary
time, by a finite compact support cover, stationarity off that support, and
finite time subdivision.  The near-zero full-`W` smooth neighborhoods are the
ones produced by native compact-support completeness; no global flow or
boundaryless certificate is used. -/
theorem contMDiff_compact_native_solution_family
    (Φ:W→ℝ→W) (K:Set W)
    (hK:IsCompact K) (hclosed:IsClosed K)
    (hzero:∀x,Φ x 0=x) (hadd:∀x s t,Φ x (t+s)=Φ (Φ x s) t)
    (hstationary:∀x,x∉K→∀t,Φ x t=x)
    (hlocal:∀p:W,∃O:Set W,IsOpen O ∧ p∈O ∧ ∃T:ℝ,0<T ∧
      ContMDiffOn (𝓘(ℝ,ℝ).prod J) J ∞ (fun q:ℝ×W=>Φ q.2 q.1)
        (Ioo (-T) T ×ˢ O)) :
    ContMDiff (𝓘(ℝ,ℝ).prod J) J ∞ (fun q:ℝ×W=>Φ q.2 q.1) := by
  classical
  choose O hO hp T hT hcont using hlocal
  obtain ⟨s,hs⟩:=hK.elim_finite_subcover O hO (fun p _=>mem_iUnion.mpr ⟨p,hp p⟩)
  have hmin:∃ε:ℝ,0<ε ∧ ∀p∈s,ε≤T p := by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert p s hps ih =>
      obtain ⟨ε,hε,hle⟩:=ih
      refine ⟨min ε (T p),lt_min hε (hT p),?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle q hq)
  obtain ⟨ε,hε,hle⟩:=hmin
  have hstrip:∀t∈Ioo (-ε) ε,∀x:W,
      ContMDiffAt (𝓘(ℝ,ℝ).prod J) J ∞ (fun q:ℝ×W=>Φ q.2 q.1) (t,x) := by
    intro t ht x
    by_cases hx:x∈K
    · obtain ⟨p,hps,hxp⟩:=mem_iUnion₂.mp (hs hx)
      have htT:t∈Ioo (-T p) (T p) :=
        ⟨by linarith [ht.1,hle p hps],by linarith [ht.2,hle p hps]⟩
      exact (hcont p (t,x) ⟨htT,hxp⟩).contMDiffAt
        ((isOpen_Ioo.prod (hO p)).mem_nhds ⟨htT,hxp⟩)
    · apply contMDiffAt_snd.congr_of_eventuallyEq
      have hn:∀ᶠq:ℝ×W in 𝓝 (t,x),q.2∉K :=
        (continuous_snd.continuousAt : ContinuousAt (fun q:ℝ×W=>q.2) (t,x)).eventually
          (hclosed.isOpen_compl.mem_nhds hx)
      filter_upwards [hn] with q hq
      exact hstationary q.2 hq q.1
  have hsmall:∀t∈Ioo (-ε) ε,ContMDiff J J ∞ (fun x:W=>Φ x t) := by
    intro t ht x
    exact (hstrip t ht x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hmul:∀n:ℕ,∀t∈Ioo (-ε) ε,ContMDiff J J ∞ (fun x:W=>Φ x ((n:ℝ)*t)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa only [Nat.cast_zero,zero_mul,hzero,id_eq]
        using (show ContMDiff J J ∞ (fun x:W=>x) from contMDiff_id)
    | succ n ih =>
      intro t ht
      have hcomp:ContMDiff J J ∞ (fun x:W=>Φ (Φ x ((n:ℝ)*t)) t) :=
        (hsmall t ht).comp (ih t ht)
      simpa only [←hadd,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] using hcomp
  have htime:∀t:ℝ,ContMDiff J J ∞ (fun x:W=>Φ x t) := by
    intro t
    obtain ⟨n,hn⟩:=exists_nat_gt (|t|/ε)
    have hn0:0<(n:ℝ) := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hε.le) hn
    have hdiv:|t/(n:ℝ)|<ε := by
      rw [abs_div,abs_of_pos hn0,div_lt_iff₀ hn0]
      have hh:|t|<(n:ℝ)*ε := (div_lt_iff₀ hε).mp hn
      nlinarith
    have h:=hmul n (t/(n:ℝ)) (abs_lt.mp hdiv)
    simpa only [mul_div_cancel₀ t (ne_of_gt hn0)] using h
  intro q
  have h0:(0:ℝ)∈Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hc : ContMDiffAt (𝓘(ℝ,ℝ).prod J) J ∞
      (fun z:ℝ×W=>Φ (Φ z.2 q.1) (z.1-q.1)) q := by
    have hsub:ContMDiffAt (𝓘(ℝ,ℝ).prod J) (𝓘(ℝ,ℝ)) ∞
        (fun z:ℝ×W=>z.1-q.1) q :=
      (show ContDiff ℝ ∞ (fun y:ℝ=>y-q.1) from contDiff_id.sub contDiff_const).contMDiff.contMDiffAt.comp q contMDiffAt_fst
    have hi:ContMDiffAt (𝓘(ℝ,ℝ).prod J) ((𝓘(ℝ,ℝ)).prod J) ∞
        (fun z:ℝ×W=>(z.1-q.1,Φ z.2 q.1)) q :=
      hsub.prodMk ((htime q.1).contMDiffAt.comp q contMDiffAt_snd)
    exact (hstrip (q.1-q.1) (by simpa only [sub_self] using h0) (Φ q.2 q.1)).comp q hi
  convert hc using 1
  funext z
  rw [←hadd,sub_add_cancel]

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
/-- Upgrade the ACTUAL frozen complete native family to arbitrary-time joint
`C∞`, on the SAME vector field `V`, the same physical capped cylinder, and
with all the same integral-curve, flow-law, end/support and stationarity
conclusions.  The local full-`W` smooth neighborhoods are consumed, not
replaced by a global smoothness hypothesis. -/
theorem exists_smooth_native_complete_family
    (V:(z:W)→TangentSpace J z)
    (hc:IsCompact (tsupport V)) (hfamily:HasNativeCompleteSolutionFamily U V) :
    ∃Φ:W→ℝ→W,
      (∀x,Φ x 0=x) ∧ (∀x,IsMIntegralCurve (Φ x) V) ∧
      (∀x s t,Φ x (t+s)=Φ (Φ x s) t) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod J) J ∞ (fun q:ℝ×W=>Φ q.2 q.1) ∧
      (∀x t,(Φ x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (Φ x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P))) ∧
        (Φ x t∈tsupport V ↔ x∈tsupport V)) ∧
      (∀x,x∉tsupport V→∀t,Φ x t=x) := by
  obtain ⟨Φ,hzero,hcurve,hadd,hends,hstationary,hlocal⟩:=hfamily
  refine ⟨Φ,hzero,hcurve,hadd,?_,hends,hstationary⟩
  exact contMDiff_compact_native_solution_family U Φ (tsupport V) hc
    isClosed_closure hzero hadd hstationary hlocal

end Poincare4D.NativeRegularSlabProduct
