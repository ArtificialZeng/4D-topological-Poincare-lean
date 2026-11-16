import B2SBirthProduct
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Poincare4D.B2S

theorem hasFDerivAt_productBirth {a R c : ℝ} (C : ProductCutoffs a R c)
    (s0 s1 : ℝ) (p : BirthSpace) :
    HasFDerivAt (productBirth C s0 s1) (productD C s0 s1 p) p := by
  have ht : HasFDerivAt (fun z : BirthSpace => z.1) (ContinuousLinearMap.fst ℝ ℝ BirthTrans) p :=
    (ContinuousLinearMap.fst ℝ ℝ BirthTrans).hasFDerivAt
  have hy : HasFDerivAt (fun z : BirthSpace => z.2) (ContinuousLinearMap.snd ℝ ℝ BirthTrans) p :=
    (ContinuousLinearMap.snd ℝ ℝ BirthTrans).hasFDerivAt
  have hu := (C.u_deriv p.1).hasFDerivAt.comp p ht
  have hv := (C.v_deriv p.2).comp p hy
  have hq := (hasFDerivAt_transverseQ p.2).comp p hy
  have hf := ((ht.pow 3).add (((hasFDerivAt_const s0 p).sub
    ((hu.mul hv).mul_const (s0+s1))).mul ht)).add hq
  change HasFDerivAt (productBirth C s0 s1) _ p at hf
  convert hf using 1
  apply ContinuousLinearMap.ext
  intro w
  simp [productD,productDX,productDT,productSlopeX,Function.comp_apply]
  ring

theorem fderiv_productBirth {a R c : ℝ} (C : ProductCutoffs a R c)
    (s0 s1 : ℝ) (p : BirthSpace) :
    fderiv ℝ (productBirth C s0 s1) p = productD C s0 s1 p :=
  (hasFDerivAt_productBirth C s0 s1 p).fderiv

theorem product_critical_iff {a R c : ℝ} (C : ProductCutoffs a R c)
    (s0 s1 : ℝ) (p : BirthSpace) :
    fderiv ℝ (productBirth C s0 s1) p = 0 ↔
      productDX C s0 s1 p = 0 ∧ productDT C s0 s1 p = 0 := by
  rw [fderiv_productBirth]
  constructor
  · intro h
    have hx := congrArg (fun L : BirthSpace →L[ℝ] ℝ => L (1,0)) h
    have hdx : productDX C s0 s1 p = 0 := by simpa [productD] using hx
    refine ⟨hdx,?_⟩
    ext y
    have hy := congrArg (fun L : BirthSpace →L[ℝ] ℝ => L (0,y)) h
    simpa [productD] using hy
  · rintro ⟨hx,hy⟩
    simp [productD,hx,hy]

theorem productBirth_smooth {a R c : ℝ} (C : ProductCutoffs a R c) (s0 s1 : ℝ) :
    ContDiff ℝ ∞ (productBirth C s0 s1) := by
  have hu := C.u_smooth
  have hv := C.v_smooth
  unfold productBirth transverseQ
  fun_prop

theorem productBirth_core {a R c : ℝ} (C : ProductCutoffs a R c) (s0 s1 : ℝ)
    (p : BirthSpace) (ht : |p.1| ≤ a) (hy : ‖p.2‖ ≤ R) :
    productBirth C s0 s1 p = p.1^3-s1*p.1+transverseQ p.2 := by
  unfold productBirth
  rw [(C.u_core _ ht).1,(C.v_core _ hy).1]
  ring

def positiveBaseline (s0 : ℝ) (p : BirthSpace) : ℝ :=
  p.1^3+s0*p.1+transverseQ p.2

def productSupport (a R : ℝ) : Set BirthSpace :=
  Set.Icc (-2*a) (2*a) ×ˢ Metric.closedBall 0 (2*R)

theorem productSupport_compact (a R : ℝ) : IsCompact (productSupport a R) :=
  isCompact_Icc.prod (isCompact_closedBall 0 (2*R))

theorem productBirth_outside {a R c : ℝ} (C : ProductCutoffs a R c) (s0 s1 : ℝ) :
    Set.EqOn (productBirth C s0 s1) (positiveBaseline s0) (productSupport a R)ᶜ := by
  intro p hp
  by_cases ht : 2*a ≤ |p.1|
  · simp [productBirth,positiveBaseline,(C.u_outer _ ht).1]
  · have ht' : p.1 ∈ Set.Icc (-2*a) (2*a) := by
      have h := abs_lt.mp (lt_of_not_ge ht)
      constructor <;> linarith [h.1,h.2]
    have hy : 2*R ≤ ‖p.2‖ := by
      by_contra hh
      apply hp
      exact ⟨ht',by simpa [Metric.mem_closedBall,dist_zero_right] using (le_of_lt (lt_of_not_ge hh))⟩
    simp [productBirth,positiveBaseline,(C.v_outer _ hy).1]
end Poincare4D.B2S
