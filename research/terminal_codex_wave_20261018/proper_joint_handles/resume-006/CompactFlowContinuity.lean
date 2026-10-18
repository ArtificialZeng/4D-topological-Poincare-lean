import ActualNativeCompleteDynamics

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology
namespace Poincare4D.NativeRegularSlabProduct

/-- The existing complete family becomes jointly continuous by a finite
support cover, stationarity off that support, and finite time subdivision.
Local continuity is the proved full-W smooth local conclusion consumed below;
no global flow-continuity certificate is used. -/
theorem continuous_compact_solution_family
    {X:Type*} [TopologicalSpace X] (Φ:X→ℝ→X) (K:Set X)
    (hK:IsCompact K) (hKclosed:IsClosed K)
    (hzero:∀x,Φ x 0=x) (hadd:∀x s t,Φ x (t+s)=Φ (Φ x s) t)
    (hstationary:∀x,x∉K→∀t,Φ x t=x)
    (hlocal:∀p:X,∃O:Set X,IsOpen O ∧ p∈O ∧ ∃T:ℝ,0<T ∧
      ContinuousOn (fun q:ℝ×X=>Φ q.2 q.1) (Ioo (-T) T ×ˢ O)) :
    Continuous (fun q:ℝ×X=>Φ q.2 q.1) := by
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
  have hstrip:∀t∈Ioo (-ε) ε,∀x:X,
      ContinuousAt (fun q:ℝ×X=>Φ q.2 q.1) (t,x) := by
    intro t ht x
    by_cases hx:x∈K
    · obtain ⟨p,hps,hxp⟩:=mem_iUnion₂.mp (hs hx)
      have htT:t∈Ioo (-T p) (T p) := ⟨by linarith [ht.1,hle p hps],by linarith [ht.2,hle p hps]⟩
      exact (hcont p (t,x) ⟨htT,hxp⟩).continuousAt
        ((isOpen_Ioo.prod (hO p)).mem_nhds ⟨htT,hxp⟩)
    · apply continuousAt_snd.congr_of_eventuallyEq
      have hn:∀ᶠq:ℝ×X in 𝓝 (t,x),q.2∉K :=
        (continuous_snd.continuousAt : ContinuousAt (fun q:ℝ×X=>q.2) (t,x)).eventually (hKclosed.isOpen_compl.mem_nhds hx)
      filter_upwards [hn] with q hq
      exact hstationary q.2 hq q.1
  have hsmall:∀t∈Ioo (-ε) ε,Continuous (fun x=>Φ x t) := by
    intro t ht
    rw [continuous_iff_continuousAt]
    intro x
    exact (hstrip t ht x).comp (continuous_const.prodMk continuous_id).continuousAt
  have hmul:∀n:ℕ,∀t∈Ioo (-ε) ε,Continuous (fun x=>Φ x ((n:ℝ)*t)) := by
    intro n
    induction n with
    | zero => intro t ht; simpa only [Nat.cast_zero,zero_mul,hzero,id_eq] using (show Continuous (fun x:X=>x) from continuous_id)
    | succ n ih =>
      intro t ht
      have hcomp:Continuous (fun x=>Φ (Φ x ((n:ℝ)*t)) t) := (hsmall t ht).comp (ih t ht)
      simpa only [←hadd,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] using hcomp
  have htime:∀t:ℝ,Continuous (fun x=>Φ x t) := by
    intro t
    obtain ⟨n,hn⟩:=exists_nat_gt (|t|/ε)
    have hn0:0<(n:ℝ) := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hε.le) hn
    have hdiv:|t/(n:ℝ)|<ε := by
      rw [abs_div,abs_of_pos hn0,div_lt_iff₀ hn0]
      have hh:|t|<(n:ℝ)*ε := (div_lt_iff₀ hε).mp hn
      nlinarith
    have h:=hmul n (t/(n:ℝ)) (abs_lt.mp hdiv)
    simpa only [mul_div_cancel₀ t (ne_of_gt hn0)] using h
  rw [continuous_iff_continuousAt]
  intro q
  have h0:(0:ℝ)∈Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hc : ContinuousAt (fun z:ℝ×X=>Φ (Φ z.2 q.1) (z.1-q.1)) q := by
    have hi:ContinuousAt (fun z:ℝ×X=>(z.1-q.1,Φ z.2 q.1)) q :=
      ((continuous_fst.sub continuous_const).prodMk
        ((htime q.1).comp continuous_snd)).continuousAt
    exact (hstrip (q.1-q.1) (by simpa only [sub_self] using h0) (Φ q.2 q.1)).comp (f:=fun z:ℝ×X=>(z.1-q.1,Φ z.2 q.1)) (x:=q) hi
  convert hc using 1
  funext z
  rw [←hadd,sub_add_cancel]
end Poincare4D.NativeRegularSlabProduct
