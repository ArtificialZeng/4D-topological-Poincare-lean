import ActualNativeSlabProductsSupplier
import ActualFullLevelSmoothFactor

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.RegularLevelSmoothTransport

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace X] [ChartedSpace H X]

/-- Global joint C∞, proved for the SAME compactly supported solution family
from its real local C∞ neighborhoods and flow law. No global-smooth-flow
certificate is assumed; no boundarylessness is required. -/
theorem contMDiff_compact_solution_family
    (Φ : X→ℝ→X) (K : Set X) (hK : IsCompact K) (hKclosed : IsClosed K)
    (hzero : ∀x,Φ x 0=x) (hadd : ∀x s t,Φ x (t+s)=Φ (Φ x s) t)
    (hstationary : ∀x,x∉K→∀t,Φ x t=x)
    (hlocal : ∀p : X, ∃O : Set X, IsOpen O ∧ p∈O ∧ ∃T : ℝ, 0<T ∧
      ContMDiffOn (𝓘(ℝ,ℝ).prod I) I ∞
        (fun q : ℝ×X => Φ q.2 q.1) (Ioo (-T) T ×ˢ O)) :
    ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun q : ℝ×X => Φ q.2 q.1) := by
  choose O hO hp T hT hsm using hlocal
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover O hO
    (fun p _ => mem_iUnion.mpr ⟨p,hp p⟩)
  have hmin : ∃ε : ℝ, 0<ε ∧ ∀p∈s, ε≤T p := by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert p s hps ih =>
      obtain ⟨ε,hε,hle⟩ := ih
      refine ⟨min ε (T p),lt_min hε (hT p),?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle q hq)
  obtain ⟨ε,hε,hle⟩ := hmin
  have hstrip : ∀t∈Ioo (-ε) ε, ∀x : X,
      ContMDiffAt (𝓘(ℝ,ℝ).prod I) I ∞ (fun q : ℝ×X => Φ q.2 q.1) (t,x) := by
    intro t ht x
    by_cases hx : x∈K
    · obtain ⟨p,hps,hxp⟩ := mem_iUnion₂.mp (hs hx)
      have htT : t∈Ioo (-T p) (T p) :=
        ⟨by linarith [ht.1,hle p hps],by linarith [ht.2,hle p hps]⟩
      exact (hsm p (t,x) ⟨htT,hxp⟩).contMDiffAt
        ((isOpen_Ioo.prod (hO p)).mem_nhds ⟨htT,hxp⟩)
    · apply contMDiffAt_snd.congr_of_eventuallyEq
      have hn : ∀ᶠq : ℝ×X in 𝓝 (t,x), q.2∉K :=
        (continuous_snd.continuousAt : ContinuousAt (fun q : ℝ×X => q.2) (t,x)).eventually
          (hKclosed.isOpen_compl.mem_nhds hx)
      filter_upwards [hn] with q hq
      exact hstationary q.2 hq q.1
  have hsmall : ∀t∈Ioo (-ε) ε, ContMDiff I I ∞ (fun x => Φ x t) := by
    intro t ht x
    exact (hstrip t ht x).comp x (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have hmul : ∀n : ℕ, ∀t∈Ioo (-ε) ε,
      ContMDiff I I ∞ (fun x => Φ x ((n:ℝ)*t)) := by
    intro n
    induction n with
    | zero =>
      intro t _ht
      simpa only [Nat.cast_zero,zero_mul,hzero,id_eq] using
        (show ContMDiff I I ∞ (fun x : X => x) from contMDiff_id)
    | succ n ih =>
      intro t ht
      have hcomp : ContMDiff I I ∞ (fun x => Φ (Φ x ((n:ℝ)*t)) t) :=
        (hsmall t ht).comp (ih t ht)
      simpa only [←hadd,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] using hcomp
  have htime : ∀t : ℝ, ContMDiff I I ∞ (fun x => Φ x t) := by
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt (|t|/ε)
    have hn0 : 0<(n:ℝ) := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hε.le) hn
    have hdiv : |t/(n:ℝ)|<ε := by
      rw [abs_div,abs_of_pos hn0,div_lt_iff₀ hn0]
      have hh : |t|<(n:ℝ)*ε := (div_lt_iff₀ hε).mp hn
      nlinarith
    have h := hmul n (t/(n:ℝ)) (abs_lt.mp hdiv)
    simpa only [mul_div_cancel₀ t (ne_of_gt hn0)] using h
  intro q
  have h0 : (0:ℝ)∈Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hc : ContMDiffAt (𝓘(ℝ,ℝ).prod I) I ∞
      (fun z : ℝ×X => Φ (Φ z.2 q.1) (z.1-q.1)) q := by
    have hi : ContMDiffAt (𝓘(ℝ,ℝ).prod I) (𝓘(ℝ,ℝ).prod I) ∞
        (fun z : ℝ×X => (z.1-q.1,Φ z.2 q.1)) q :=
      ((contMDiff_fst.sub contMDiff_const).prodMk
        ((htime q.1).comp contMDiff_snd)).contMDiffAt
    exact (hstrip (q.1-q.1) (by simpa only [sub_self] using h0) (Φ q.2 q.1)).comp q hi
  convert hc using 1
  funext z
  rw [←hadd,sub_add_cancel]

end Poincare4D.RegularLevelSmoothTransport
