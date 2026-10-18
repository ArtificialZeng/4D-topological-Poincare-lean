import FiniteActualDiskClearing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A finite chain of genuine regular moves gives one jointly smooth,
proper, compactly supported regular homotopy. The time reparametrizations
have an actual common constant interval, so no differentiability at a
piecewise junction is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.SmoothRegularConcatenation
open Set Filter Topology
open scoped ContDiff Manifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {H H' N M : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace N] [TopologicalSpace M] [ChartedSpace H N] [ChartedSpace H' M]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}

def Step (P : Set N) (f g : C(N,M)) : Prop :=
  ∃ G : ℝ → C(N,M),
    ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun z : ℝ × N => G z.1 z.2) ∧
    (∀ t x,IsDiffImmersionAt I J (G t) x) ∧
    (∀ t,IsProperMap (G t)) ∧ (∀ x,G 0 x=f x) ∧ (∀ x,G 1 x=g x) ∧
    (∃ K : Set N,IsCompact K ∧ ∀ t x,x∉K → G t x=f x) ∧
    ∀ t x,x∈P → G t x=f x

theorem Step.refl (P : Set N) (f : C(N,M)) (hf : ContMDiff I J ∞ f)
    (hi : ∀ x,IsDiffImmersionAt I J f x) (hp : IsProperMap f) :
    Step (I:=I) (J:=J) P f f :=
  ⟨fun _ => f,hf.comp contMDiff_snd,(fun _ => hi),(fun _ => hp),
    (fun _ => rfl),(fun _ => rfl),⟨∅,isCompact_empty,fun _ _ _ => rfl⟩,fun _ _ _ => rfl⟩

/-- Concatenate actual regular families with a genuine constant overlap.
All times remain immersions and proper maps; one compact union supports it. -/
theorem Step.trans {P : Set N} {f g k : C(N,M)}
    (hfg : Step (I:=I) (J:=J) P f g) (hgk : Step (I:=I) (J:=J) P g k) :
    Step (I:=I) (J:=J) P f k := by
  classical
  obtain ⟨A,hA,hAi,hAp,hA0,hA1,⟨KA,hKA,hAfix⟩,hAP⟩ := hfg
  obtain ⟨B,hB,hBi,hBp,hB0,hB1,⟨KB,hKB,hBfix⟩,hBP⟩ := hgk
  let a : ℝ → ℝ := fun t => Real.smoothTransition (4*t)
  let b : ℝ → ℝ := fun t => Real.smoothTransition (4*t-3)
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hb : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have ha1 (t : ℝ) (ht : 1/4≤t) : a t=1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hb0 (t : ℝ) (ht : t≤3/4) : b t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  let G : ℝ → N → M := fun t x => if t≤1/2 then A (a t) x else B (b t) x
  have hAs : ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun p : ℝ × N => A (a p.1) p.2) :=
    hA.comp ((ha.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hBs : ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun p : ℝ × N => B (b p.1) p.2) :=
    hB.comp ((hb.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hGA (t : ℝ) (ht : t<3/4) (x : N) : G t x=A (a t) x := by
    dsimp only [G]
    split_ifs with h
    · rfl
    · rw [hb0 t ht.le,ha1 t (by linarith),hB0,hA1]
  have hGB (t : ℝ) (ht : 1/4<t) (x : N) : G t x=B (b t) x := by
    dsimp only [G]
    split_ifs with h
    · rw [ha1 t ht.le,hb0 t (by linarith),hA1,hB0]
    · rfl
  have hG : ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun p : ℝ × N => G p.1 p.2) := by
    intro p
    by_cases hp : p.1<3/4
    · apply (hAs p).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with v hv
      exact hGA v.1 hv v.2
    · have hp' : 1/4<p.1 := by linarith
      apply (hBs p).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp'] with v hv
      exact hGB v.1 hv v.2
  let GC : ℝ → C(N,M) := fun t => ⟨G t,(hG.comp (contMDiff_const.prodMk contMDiff_id)).continuous⟩
  have hfunA (t : ℝ) (ht : t≤1/2) : (GC t : N → M)=(A (a t) : N → M) := by
    funext x
    change (if t≤1/2 then A (a t) x else B (b t) x)=A (a t) x
    exact ite_eq_left ht
  have hfunB (t : ℝ) (ht : ¬ t≤1/2) : (GC t : N → M)=(B (b t) : N → M) := by
    funext x
    change (if t≤1/2 then A (a t) x else B (b t) x)=B (b t) x
    exact ite_eq_right ht
  have hGi (t : ℝ) (x : N) : IsDiffImmersionAt I J (GC t) x := by
    by_cases ht : t≤1/2
    · rw [hfunA t ht]
      exact hAi (a t) x
    · rw [hfunB t ht]
      exact hBi (b t) x
  have hGp (t : ℝ) : IsProperMap (GC t) := by
    by_cases ht : t≤1/2
    · rw [hfunA t ht]
      exact hAp (a t)
    · rw [hfunB t ht]
      exact hBp (b t)
  have hG0 (x : N) : GC 0 x=f x := by
    change G 0 x=f x
    rw [hGA 0 (by norm_num)]
    simpa only [a,mul_zero,Real.smoothTransition.zero] using hA0 x
  have hG1 (x : N) : GC 1 x=k x := by
    change G 1 x=k x
    rw [hGB 1 (by norm_num)]
    have hb1 : b 1=1 := Real.smoothTransition.one_of_one_le (by norm_num)
    rw [hb1,hB1]
  refine ⟨GC,hG,hGi,hGp,hG0,hG1,⟨KA∪KB,hKA.union hKB,?_⟩,?_⟩
  · intro t x hx
    have hxa : x∉KA := fun h => hx (Or.inl h)
    have hxb : x∉KB := fun h => hx (Or.inr h)
    change G t x=f x
    dsimp only [G]
    split_ifs
    · exact hAfix _ x hxa
    · exact (hBfix _ x hxb).trans ((hA1 x).symm.trans (hAfix 1 x hxa))
  · intro t x hx
    change G t x=f x
    dsimp only [G]
    split_ifs
    · exact hAP _ x hx
    · exact (hBP _ x hx).trans ((hA1 x).symm.trans (hAP 1 x hx))

/-- The actual finite regular chain is converted to one smooth regular
family. The initial map supplies the constant family for an empty chain. -/
theorem step_of_finite_chain {P : Set N} {f g : C(N,M)}
    (hf : ContMDiff I J ∞ f) (hi : ∀ x,IsDiffImmersionAt I J f x) (hp : IsProperMap f)
    (h : Relation.ReflTransGen (Step (I:=I) (J:=J) P) f g) : Step (I:=I) (J:=J) P f g := by
  induction h with
  | refl => exact Step.refl P f hf hi hp
  | @tail g k hfg hgk ih => exact ih.trans hgk

end Poincare4D.CoreReembedding.SmoothRegularConcatenation
