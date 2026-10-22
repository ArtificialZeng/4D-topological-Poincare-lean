import PositiveTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualPositiveBoundaryTwist
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
@[simp] theorem T_apply (w : Four) (i : Fin 4) : T w i=if i=1 then -w i else w i := by by_cases h : i=1 <;> simp [T,h]
@[simp] theorem T_involution (w : Four) : T (T w)=w := by ext i; by_cases h : i=1 <;> simp [h]
theorem T_injective : Injective T := fun x y h => by simpa using congrArg T h
@[simp] theorem T_baseline (q : Plane) : T (straightBaseline q)=straightBaseline q := by
  ext i; fin_cases i <;> simp [straightBaseline]
@[simp] theorem T_sheet (w : Four) : T w∈sheet ↔ w∈sheet := by simp [sheet]
@[simp] theorem T_e1 : T ClosedBoundaryTwistPatch.e1= -ClosedBoundaryTwistPatch.e1 := by
  ext i; fin_cases i <;> simp [ClosedBoundaryTwistPatch.e1]
@[simp] theorem T_e2 : T ClosedBoundaryTwistPatch.e2=ClosedBoundaryTwistPatch.e2 := by
  ext i; fin_cases i <;> simp [ClosedBoundaryTwistPatch.e2]
@[simp] theorem T_e3 : T ClosedBoundaryTwistPatch.e3=ClosedBoundaryTwistPatch.e3 := by
  ext i; fin_cases i <;> simp [ClosedBoundaryTwistPatch.e3]
@[fun_prop] theorem positive_smooth : ContDiff ℝ ∞ Fplus := T.contDiff.comp patch_smooth
theorem positive_hasFDerivAt (q : Plane) :
    HasFDerivAt Fplus (T.comp (fderiv ℝ completePatch q)) q :=
  T.hasFDerivAt.comp q (patch_smooth.differentiable (by norm_num) q).hasFDerivAt
@[simp] theorem positive_fderiv (q : Plane) : fderiv ℝ Fplus q=T.comp (fderiv ℝ completePatch q) :=
  (positive_hasFDerivAt q).fderiv
@[simp] theorem sheetReadingPlus_eq : sheetReadingPlus=sheetReading := by
  funext q; simp [sheetReadingPlus,sheetReading,Fplus]
theorem positive_geometry {τ : ℝ} (ht : flatTime τ=1/4)
    (h : ContDiff ℝ ∞ completePatch ∧
      (∀ q, Injective (fderiv ℝ completePatch q)) ∧
      InjOn completePatch {q | 0≤q.2} ∧
      EqOn completePatch straightBaseline {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2} ∧
      (∀ q, 0≤q.2 → completePatch q≠straightBaseline q → q∈supportContainer) ∧
      (∀ u, completePatch (u,0)=![u,0,0,0]) ∧
      (∀ u a, fderiv ℝ completePatch (u,0) (a,0)=![a,0,0,0]) ∧
      (∀ u, fderiv ℝ completePatch (u,0) (0,1)=
        ![0,Real.sin (angle u),Real.cos (angle u),-Real.sin (angle u)/2]) ∧
      (∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
        (completePatch (u,v)∈sheet ↔ v=0 ∨ (u=τ ∧ v=1/2))) ∧
      completePatch (τ,1/2)=![τ,1/2,0,0] ∧
      (∀ a b, fderiv ℝ sheetReading (τ,1/2) (a,b)=
        (-Real.pi*deriv flatTime τ*a,Real.pi*deriv flatTime τ*a/2+b/2)) ∧
      Bijective (fderiv ℝ sheetReading (τ,1/2))) : positiveGeometryAt τ := by
  rcases h with ⟨_,hr,hi,hfixed,hs,hb,hbt,hbi,hinc,hcross,hd,hbij⟩
  refine ⟨positive_smooth,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q; simpa only [positive_fderiv,ContinuousLinearMap.coe_comp] using T_injective.comp (hr q)
  · intro q hq p hp he; exact hi hq hp (T_injective he)
  · intro q hq; change T (completePatch q)=_; rw [hfixed hq,T_baseline]
  · intro q hq hn; apply hs q hq; intro he; apply hn; change T (completePatch q)=_; rw [he,T_baseline]
  · intro u; change T (completePatch (u,0))=_; rw [hb]; ext i; fin_cases i <;> simp
  · intro u a; rw [positive_fderiv]; change T (fderiv ℝ completePatch (u,0) (a,0))=_
    rw [hbt]; ext i; fin_cases i <;> simp
  · intro u; rw [positive_fderiv]; change T (fderiv ℝ completePatch (u,0) (0,1))=_
    rw [hbi]; ext i; fin_cases i <;> simp
  · intro u v hu hu1 hv hv2; simpa [Fplus] using hinc u v hu hu1 hv hv2
  · change T (completePatch (τ,1/2))=_; rw [hcross]; ext i; fin_cases i <;> norm_num
  · simpa only [sheetReadingPlus_eq] using hd
  · simpa only [sheetReadingPlus_eq] using hbij
end Poincare4D.ActualPositiveBoundaryTwist
