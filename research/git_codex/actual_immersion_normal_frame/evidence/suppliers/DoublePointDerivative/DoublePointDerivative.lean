import DoublePointTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualDoublePointNormalForm
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ManifoldRelativeCompletion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem transport_apply {a b : X} (h : a=b) (v : EuclideanSpace ℝ (Fin 4)) :
    tangentTransport h v = v := by subst b; rfl

/-- The sum map uses the actual translated original branches in ONE native chart. -/
def branchSum (f g : ℂ → X) (x y : ℂ) (q : X) : Ambient → Ambient :=
  fun z => nativeInteriorChart q (f (x+z.1)) + nativeInteriorChart q (g (y+z.2)) -
    nativeInteriorChart q q

def branchDomain (f g : ℂ → X) (x y : ℂ) (q : X) : Set Ambient :=
  {z | f (x+z.1) ∈ (nativeInteriorChart q).source ∧
       g (y+z.2) ∈ (nativeInteriorChart q).source}

theorem branch_sum_smooth (f g : ℂ → X) (hf : ContMDiff IPlane JFour ∞ f)
    (hg : ContMDiff IPlane JFour ∞ g) (x y : ℂ) (q : X) :
    IsOpen (branchDomain f g x y q) ∧
    ContDiffOn ℝ ∞ (branchSum f g x y q) (branchDomain f g x y q) := by
  let e := nativeInteriorChart q
  have hleft : ContMDiff ICoord JFour ∞ (fun z : Ambient => f (x+z.1)) :=
    hf.comp ((contDiff_const.add contDiff_fst).contMDiff)
  have hright : ContMDiff ICoord JFour ∞ (fun z : Ambient => g (y+z.2)) :=
    hg.comp ((contDiff_const.add contDiff_snd).contMDiff)
  refine ⟨(e.open_source.preimage hleft.continuous).inter
    (e.open_source.preimage hright.continuous),?_⟩
  intro z hz
  have ha := (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz.1)).comp z (hleft z)
  have hb := (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz.2)).comp z (hright z)
  exact (ha.contDiffAt.add hb.contDiffAt |>.sub contDiffAt_const).contDiffWithinAt

/-- Coordinate Jacobians are literally the native chain rule in the actual common chart. -/
theorem chart_derivative_apply (f : ℂ → X) (hf : ContMDiff IPlane JFour ∞ f)
    (x : ℂ) (q : X) (hx : f x=q) (hint : JFour.IsInteriorPoint q) (u : ℂ) :
    fderiv ℝ ((nativeInteriorChart q) ∘ f) x u =
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
        mfderiv JFour ICoord (nativeInteriorChart q) q)
      ((show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour f x) u) := by
  let e := nativeInteriorChart q
  have hm := mfderiv_comp x
    (e.mdifferentiableAt (by simp) (hx.symm ▸ mem_nativeInteriorChart_source q hint))
    (hf.mdifferentiableAt (by simp))
  have hm' : (show ℂ →L[ℝ] Ambient from mfderiv IPlane ICoord (e ∘ f) x) =
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord e (f x)).comp
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour f x) := hm
  have hn : (show ℂ →L[ℝ] Ambient from mfderiv IPlane ICoord (e ∘ f) x) =
      fderiv ℝ (e ∘ f) x := by rw [mfderiv_eq_fderiv]; rfl
  have heq := congrArg (fun z =>
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord e z)) hx
  rw [hn,heq] at hm'
  exact congrArg (fun L => L u) hm'

/-- Raw native DIFFERENCE surjectivity produces invertibility of the actual chart SUM Jacobian. -/
theorem branch_sum_invertible (f g : ℂ → X) (hf : ContMDiff IPlane JFour ∞ f)
    (hg : ContMDiff IPlane JFour ∞ g) (x y : ℂ) (q : X)
    (hx : f x=q) (hy : g y=q) (hint : JFour.IsInteriorPoint q)
    (ht : Surjective (nativeDifference f g x y q hx hy)) :
    (fderiv ℝ (branchSum f g x y q) 0).IsInvertible := by
  let e := nativeInteriorChart q
  have he := mem_nativeInteriorChart_source q hint
  have ha : ContDiffAt ℝ ∞ (e ∘ f) x :=
    ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (hx.symm ▸ he))).comp x (hf x)).contDiffAt
  have hb : ContDiffAt ℝ ∞ (e ∘ g) y :=
    ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (hy.symm ▸ he))).comp y (hg y)).contDiffAt
  let A := fderiv ℝ (e ∘ f) x
  let B := fderiv ℝ (e ∘ g) y
  have had : HasFDerivAt (fun z : Ambient => e (f (x+z.1)))
      (A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) 0 := by
    have ha' : HasFDerivAt (e ∘ f) A (x+(0 : Ambient).1) := by
      simpa using (ha.differentiableAt (by simp)).hasFDerivAt
    convert! ha'.comp (0 : Ambient)
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Ambient))).const_add x) using 1 <;> simp [Function.comp_def]
  have hbd : HasFDerivAt (fun z : Ambient => e (g (y+z.2)))
      (B.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) 0 := by
    have hb' : HasFDerivAt (e ∘ g) B (y+(0 : Ambient).2) := by
      simpa using (hb.differentiableAt (by simp)).hasFDerivAt
    convert! hb'.comp (0 : Ambient)
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Ambient))).const_add y) using 1 <;> simp [Function.comp_def]
  have hd := (had.add hbd).sub_const (e q)
  have hder : fderiv ℝ (branchSum f g x y q) 0 =
      A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) + B.comp (ContinuousLinearMap.snd ℝ ℂ ℂ) := hd.fderiv
  have hs : Surjective (fderiv ℝ (branchSum f g x y q) 0) := by
    obtain ⟨C0,hC0⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
      e (by simp) he
    let C : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Ambient := C0
    have hC : (C : EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient) =
        (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord e q) := hC0
    intro w
    obtain ⟨v,hv⟩ := ht (C.symm w)
    refine ⟨(v.1,-v.2),?_⟩
    rw [hder]
    have hA := chart_derivative_apply f hf x q hx hint v.1
    have hB := chart_derivative_apply g hg y q hy hint v.2
    change A v.1 + B (-v.2) = w
    rw [map_neg]
    change A v.1 - B v.2 = w
    rw [hA,hB,← hC]
    change C ((show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour f x) v.1) -
      C ((show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour g y) v.2) = w
    erw [← map_sub]
    have hv' : (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour f x) v.1 -
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour g y) v.2 = C.symm w := by
      convert! hv using 1 <;> simp [nativeDifference,transport_apply] <;> rfl
    rw [hv',C.apply_symm_apply]
  have hi : Injective (fderiv ℝ (branchSum f g x y q) 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩
end Poincare4D.ActualDoublePointNormalForm
