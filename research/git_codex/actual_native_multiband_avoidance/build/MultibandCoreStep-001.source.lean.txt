import NativeMultibandAvoidanceRaw

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeMultibandAvoidance
open ActualNativeFiniteAvoidance
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalCompactChartCover (nativeBand)
open ActualFiniteChartRelativeAvoidance (SmoothChartTransport)

/-- Supply the generic induction operation from actual original geometry. -/
theorem multiband_core_step {n : ℕ} (sign : Fin n → Bool) (κ : Type) [Finite κ] (k : κ → Fin n) (r s : κ → I)
    (hrs : ∀ l, 0 < (r l : ℝ) ∧ r l < s l ∧ (s l : ℝ) < 1)
    (U : Set (FiniteKinkPlumbing.Space sign)) (i : ChartIndex n)
    (z : Ambient) (a b R : ℝ) (ha : 0 < a) (hab : a < b) (hbR : b < R)
    (hball : closedBall z R ⊆ sourceSet i)
    (hKU : chartMap sign i '' (Subtype.val ⁻¹' closedBall z R) ⊆ U)
    (A T : Set (FiniteKinkPlumbing.Space sign))
    (hA : CurveImage sign A) (hT : IsCompact T) (hAT : Disjoint A T) :
    ∃ H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign,
      Controlled U (FiniteKinkBoundary.boundarySet sign) H ∧ CurveImage sign (H 1 '' A) ∧
        Disjoint (H 1 '' A) T ∧ Disjoint (H 1 '' A)
          ((⋃ l, range (nativeBand sign (k l) (r l) (s l))) ∩ chartMap sign i '' (Subtype.val ⁻¹' closedBall z a)) := by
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
    ActualFiniteNativeBandCoreProof.finiteNativeBandCoreTarget_holds.1 n sign κ k r s hrs
      ι c D f i z a b R 1 (A ×ˢ T) hD hf hfs ha hab hbR (by norm_num) hball
      (hAc.prod hT) hneq
  rw [← hAeq] at hclear
  refine ⟨H,⟨hcont,hcont',hzero,htail,_,hcomp,hKU,hfix,hbd⟩,
    curveImage_transport hAorig H hsmooth 1,?_,hclear⟩
  apply Set.disjoint_left.mpr
  intro y hyA hyT
  obtain ⟨x,hx,hxy⟩ := hyA
  exact (hprotect 1 (x,y) ⟨hx,hyT⟩).1 hxy

end Poincare4D.ActualNativeMultibandAvoidance
