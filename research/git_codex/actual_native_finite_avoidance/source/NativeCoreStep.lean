import FiniteClearingInduction
import FiniteSmoothImageTransport

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeFiniteAvoidance
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalCompactChartCover (nativeBand)
open ActualFiniteChartRelativeAvoidance (SmoothChartTransport)

/-- Only finite smooth source data. No avoidance or movement field. -/
def CurveImage {n : ℕ} (sign : Fin n → Bool) (A : Set (FiniteKinkPlumbing.Space sign)) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (c : ι → ChartIndex n) (D : ι → Set ℝ) (f : ι → ℝ → Ambient),
    (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (f j)) ∧
    (∀ j, f j '' D j ⊆ sourceSet (c j)) ∧
    A = ⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))

theorem curveImage_compact {n : ℕ} {sign : Fin n → Bool}
    {A : Set (FiniteKinkPlumbing.Space sign)} (hA : CurveImage sign A) : IsCompact A := by
  obtain ⟨ι,hι,c,D,f,hD,hf,hfs,rfl⟩ := hA
  let : Finite ι := hι
  exact (ActualFiniteSmoothImageTransportProof.finiteSmoothImageTransportTarget_holds
    n sign ℝ ι c D f hD hf hfs).1

theorem curveImage_transport {n : ℕ} {sign : Fin n → Bool}
    {A : Set (FiniteKinkPlumbing.Space sign)} (hA : CurveImage sign A)
    (H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign)
    (hH : SmoothChartTransport sign H) (t : ℝ) : CurveImage sign (H t '' A) := by
  obtain ⟨ι,hι,c,D,f,hD,hf,hfs,rfl⟩ := hA
  let : Finite ι := hι
  obtain ⟨c',D',g,hD',hg,hDc,hDeq,hgc,hmark,himage,hslice,hcomp⟩ :=
    (ActualFiniteSmoothImageTransportProof.finiteSmoothImageTransportTarget_holds
      n sign ℝ ι c D f hD hf hfs).2 H hH
  refine ⟨ι × Bool,inferInstance,c',D',fun j x => g j (t,x),hDc,
    fun j => (hslice t j).1,?_,(himage t).symm⟩
  rintro j _ ⟨x,hx,rfl⟩
  exact hg j t x hx

/-- Supply the generic induction operation from actual original geometry. -/
theorem native_core_step {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (hr : 0 < (r : ℝ)) (hrs : r < s) (hs : (s : ℝ) < 1)
    (U : Set (FiniteKinkPlumbing.Space sign)) (i : ChartIndex n)
    (z : Ambient) (a b R : ℝ) (ha : 0 < a) (hab : a < b) (hbR : b < R)
    (hball : closedBall z R ⊆ sourceSet i)
    (hKU : chartMap sign i '' (Subtype.val ⁻¹' closedBall z R) ⊆ U)
    (A T : Set (FiniteKinkPlumbing.Space sign))
    (hA : CurveImage sign A) (hT : IsCompact T) (hAT : Disjoint A T) :
    ∃ H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign,
      Controlled U (FiniteKinkBoundary.boundarySet sign) H ∧ CurveImage sign (H 1 '' A) ∧
        Disjoint (H 1 '' A) T ∧ Disjoint (H 1 '' A)
          (range (nativeBand sign k r s) ∩ chartMap sign i '' (Subtype.val ⁻¹' closedBall z a)) := by
  have hAc := curveImage_compact hA
  have hAorig := hA
  obtain ⟨ι,hι,c,D,f,hD,hf,hfs,hAeq⟩ := hA
  let : Finite ι := hι
  have hneq : ∀ p ∈ A ×ˢ T, p.1 ≠ p.2 := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ hxy
    change x = y at hxy
    subst y
    exact Set.disjoint_left.mp hAT hx hy
  obtain ⟨ρ,v,h,hmem,hmem',H,hρ,hv,hiso,hmark,hmark',hcont,hcont',hzero,
    htail,hcomp,hfix,hclosure,hbd,hprotect,hsmooth,hsmall,hclear⟩ :=
    ActualChartTargetCoreClearing.targetCoreClearingTarget_holds n sign k r s hr hrs hs
      ι c D f i z a b R 1 (A ×ˢ T) hD hf hfs ha hab hbR (by norm_num) hball
      (hAc.prod hT) hneq
  rw [← hAeq] at hclear
  refine ⟨H,⟨hcont,hcont',hzero,htail,_,hcomp,hKU,hfix,hbd⟩,
    curveImage_transport hAorig H hsmooth 1,?_,hclear⟩
  apply Set.disjoint_left.mpr
  intro y hyA hyT
  obtain ⟨x,hx,hxy⟩ := hyA
  exact (hprotect 1 (x,y) ⟨hx,hyT⟩).1 hxy

end Poincare4D.ActualNativeFiniteAvoidance
