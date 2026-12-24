import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckEndpointChart5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_EndpointSignConstancy5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_EndpointDeterminants5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! An exact sheet capture gives an invertible transition from any regular
actual sheet parametrization into the vertical coordinate plane of the
guide chart. This transports transversality and signs, not merely the
point of intersection. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

private lemma step3_guide_signCongr
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α α' β β' : Euc 2→M} {u v : Euc 2}
    (hα : α=ᶠ[𝓝 u] α') (hβ : β=ᶠ[𝓝 v] β') :
    manifoldTransverseSign4D orient α β u v=manifoldTransverseSign4D orient α' β' u v := by
  have hu := hα.eq_of_nhds
  unfold manifoldTransverseSign4D
  rw [hu]
  dsimp only
  congr 1
  unfold transverseSign transverseDiffMap
  rw [(hα.fun_comp (chartAt Euc4 (α' u))).fderiv_eq,(hβ.fun_comp (chartAt Euc4 (α' u))).fderiv_eq]

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {U : Set Euc4} (hU : IsOpen U)
  (E : Euc4→M) (inv : M→Euc4)
  (hE : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E)
  (hV : IsOpen (E '' U))
  (hInv : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (E '' U))
  (hEi : ∀ z∈U, inv (E z)=z) (hiE : ∀ y∈E '' U,E (inv y)=y)
  (hiU : ∀ y∈E '' U,inv y∈U)
  {A : Set M} (hSheet : ∀ z∈U,E z∈A ↔ z 0=0 ∧ z 1=0)
  (a : Euc 2→M) (ha : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ a)
  (harange : Set.range a⊆A)
  (q : Euc 2) (x : Euc4) (hx : x∈U) (haq : a q=E x)
  (hreg : Function.Injective (fderiv ℝ (chartAt Euc4 (a q) ∘ a) q))

include hU hE hV hInv hEi hiE hiU hSheet ha harange hx haq hreg

/-- The actual sheet transition to the vertical guide plane is smooth and
nonsingular, with an exact local equality of parametrizations. -/
theorem step3GuideSheet_transition :
    let T := euc4PrjR_A6 ∘ inv ∘ a
    let τ := fun u : Euc 2 => T u-T q
    let β := fun v : Euc 2 => E (x+euc4IncR_A6 v)
    ContDiffAt ℝ ∞ T q ∧ Function.Bijective (fderiv ℝ T q) ∧
      τ q=0 ∧ ContDiffAt ℝ ∞ τ q ∧ fderiv ℝ τ q=fderiv ℝ T q ∧
      a =ᶠ[𝓝 q] β ∘ τ := by
  intro T τ β
  have haqV : a q∈E '' U := by rw [haq]; exact ⟨x,hx,rfl⟩
  have hq : q∈a ⁻¹' (E '' U) := haqV
  have hOpen : IsOpen (a ⁻¹' (E '' U)) := hV.preimage ha.continuous
  have hH : ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (inv ∘ a) (a ⁻¹' (E '' U)) := hInv.comp ha.contMDiffOn (mapsTo_preimage _ _)
  have hTc : ContDiffAt ℝ ∞ T q := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact euc4PrjR_A6.contDiff.contMDiff.contMDiffAt.comp q (hH.contMDiffAt (hOpen.mem_nhds hq))
  have htq : T q=euc4PrjR_A6 x := by change euc4PrjR_A6 (inv (a q))=_; rw [haq,hEi x hx]
  have hxplane : x 0=0 ∧ x 1=0 := (hSheet x hx).mp (haq ▸ harange ⟨q,rfl⟩)
  have hplane (z : Euc4) (hz : z 0=0 ∧ z 1=0) : euc4IncR_A6 (euc4PrjR_A6 z)=z := by
    ext i;fin_cases i <;> simp [euc4IncR_A6,euc4PrjR_A6,euc4ToEuc2ProdCLE_A6,euc2ProdToEuc4,euc4ToEuc2Prod,hz.1,hz.2]
  have hτq : τ q=0 := sub_self _
  have hτc : ContDiffAt ℝ ∞ τ q := hTc.sub contDiffAt_const
  have hτfd : fderiv ℝ τ q=fderiv ℝ T q :=
    ((hTc.differentiableAt (by simp)).hasFDerivAt.sub_const (T q)).fderiv
  have heq : a =ᶠ[𝓝 q] β ∘ τ := by
    filter_upwards [hOpen.mem_nhds hq] with u hu
    have hz := hiU _ hu
    have he := hiE _ hu
    have hmem : E (inv (a u)) ∈ A := by rw [he]; exact harange ⟨u,rfl⟩
    have hp : (inv (a u)) 0=0 ∧ (inv (a u)) 1=0 := (hSheet _ hz).mp hmem
    change a u = E (x+euc4IncR_A6 (T u-T q))
    rw [htq,map_sub,hplane x hxplane]
    have hm : euc4IncR_A6 (T u)=inv (a u) := hplane _ hp
    rw [hm]
    rw [show x+(inv (a u)-x)=inv (a u) by abel,he]
  have hβq : β (τ q)=a q := by rw [hτq]; simp [β,haq]
  let e := chartAt Euc4 (a q)
  have hec : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (a q) :=
    (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=a q)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))
  have hβc : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ β := hE.comp (contDiff_const.add (euc4IncR_A6.contDiff : ContDiff ℝ ∞ (euc4IncR_A6 : Euc 2→Euc4))).contMDiff
  have hβdiff : DifferentiableAt ℝ (e ∘ β) (τ q) :=
    (contMDiffAt_iff_contDiffAt.mp ((hβq.symm ▸ hec).comp _ hβc.contMDiffAt)).differentiableAt (by simp)
  have hDeriv : fderiv ℝ (e ∘ a) q = (fderiv ℝ (e ∘ β) (τ q)).comp (fderiv ℝ T q) := by
    have hh : e ∘ a =ᶠ[𝓝 q] (e ∘ β) ∘ τ := heq.fun_comp e
    rw [hh.fderiv_eq,fderiv_comp _ hβdiff (hτc.differentiableAt (by simp)),hτfd]
  have hTinj : Function.Injective (fderiv ℝ T q) := by
    intro u v huv
    apply hreg
    change fderiv ℝ (e ∘ a) q u=fderiv ℝ (e ∘ a) q v
    rw [hDeriv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,huv]
  exact ⟨hTc,⟨hTinj,LinearMap.injective_iff_surjective.mp hTinj⟩,hτq,hτc,hτfd,heq⟩

/-- Hence transversality to the actual regular sheet is equivalent to
transversality to the vertical plane in the guide chart. -/
theorem step3GuideSheet_transverse_iff (f : Euc 2→M) (y : Euc 2) :
    IsManifoldTransverseAt 4 f a y q ↔
      IsManifoldTransverseAt 4 f (fun v : Euc 2 => E (x+euc4IncR_A6 v)) y 0 := by
  let β := fun v : Euc 2 => E (x+euc4IncR_A6 v)
  let T := euc4PrjR_A6 ∘ inv ∘ a
  let τ := fun u : Euc 2 => T u-T q
  obtain ⟨hTc,hTb,hτq,hτc,hτfd,heq⟩ :=
    step3GuideSheet_transition hU E inv hE hV hInv hEi hiE hiU hSheet a ha harange q x hx haq hreg
  change τ q=0 at hτq
  change ContDiffAt ℝ ∞ τ q at hτc
  change fderiv ℝ τ q=fderiv ℝ T q at hτfd
  change Function.Bijective (fderiv ℝ T q) at hTb
  change a=ᶠ[𝓝 q] β ∘ τ at heq
  have hβq : β (τ q)=a q := by rw [show τ q=0 from hτq]; simp [β,haq]
  have hβ0 : β 0=a q := by simpa only [show τ q=0 from hτq] using hβq
  let e := chartAt Euc4 (a q)
  have hec : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (a q) :=
    (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=a q)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))
  have hβc : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ β := hE.comp (contDiff_const.add (euc4IncR_A6.contDiff : ContDiff ℝ ∞ (euc4IncR_A6 : Euc 2→Euc4))).contMDiff
  have hβdiff : DifferentiableAt ℝ (e ∘ β) (τ q) :=
    (contMDiffAt_iff_contDiffAt.mp ((hβq.symm ▸ hec).comp _ hβc.contMDiffAt)).differentiableAt (by simp)
  have hDeriv : fderiv ℝ (e ∘ a) q = (fderiv ℝ (e ∘ β) 0).comp (fderiv ℝ T q) := by
    have hh : e ∘ a =ᶠ[𝓝 q] (e ∘ β) ∘ τ := heq.fun_comp e
    rw [hh.fderiv_eq,fderiv_comp _ hβdiff (hτc.differentiableAt (by simp)),hτq,hτfd]
  have hRange : LinearMap.range (fderiv ℝ (e ∘ a) q).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ β) 0).toLinearMap := by
    rw [hDeriv]
    ext z; constructor
    · rintro ⟨w,rfl⟩; exact ⟨fderiv ℝ T q w,rfl⟩
    · rintro ⟨w,rfl⟩; obtain ⟨v,hv⟩ := hTb.2 w
      exact ⟨v,by change fderiv ℝ (e ∘ β) 0 (fderiv ℝ T q v)=_; rw [hv] <;> rfl⟩
  change IsManifoldTransverseAt 4 f a y q ↔ IsManifoldTransverseAt 4 f β y 0
  unfold IsManifoldTransverseAt
  rw [hβ0]
  constructor
  · intro h hEq; specialize h hEq; rw [hEq] at h ⊢
    change _ ⊔ LinearMap.range (fderiv ℝ (e ∘ a) q).toLinearMap=⊤ at h
    change _ ⊔ LinearMap.range (fderiv ℝ (e ∘ β) 0).toLinearMap=⊤
    rwa [← hRange]
  · intro h hEq; specialize h hEq; rw [hEq] at h ⊢
    change _ ⊔ LinearMap.range (fderiv ℝ (e ∘ β) 0).toLinearMap=⊤ at h
    change _ ⊔ LinearMap.range (fderiv ℝ (e ∘ a) q).toLinearMap=⊤
    rwa [hRange]

/-- The sign multiplier for transferring from the actual sheet to the
vertical guide parametrization is the determinant sign of the smooth
transition, so it can be compared at the two connected guide endpoints. -/
theorem step3GuideSheet_sign_relation (orient : SmoothOrientation4D M)
    (f : Euc 2→M) (y : Euc 2) (hmeet : f y=a q) :
    let T := euc4PrjR_A6 ∘ inv ∘ a
    let β := fun v : Euc 2 => E (x+euc4IncR_A6 v)
    manifoldTransverseSign4D orient f a y q =
      (if 0<LinearMap.det (fderiv ℝ T q).toLinearMap then (1:ℤ) else -1) *
        manifoldTransverseSign4D orient f β y 0 := by
  intro T β
  let τ := fun u : Euc 2 => T u-T q
  obtain ⟨hTc,hTb,hτq,hτc,hτfd,heq⟩ :=
    step3GuideSheet_transition hU E inv hE hV hInv hEi hiE hiU hSheet a ha harange q x hx haq hreg
  change τ q=0 at hτq
  change ContDiffAt ℝ ∞ τ q at hτc
  change fderiv ℝ τ q=fderiv ℝ T q at hτfd
  change Function.Bijective (fderiv ℝ T q) at hTb
  change a=ᶠ[𝓝 q] β ∘ τ at heq
  have hβq : β (τ q)=a q := by rw [show τ q=0 from hτq]; simp [β,haq]
  have hβ0 : β 0=a q := by simpa only [show τ q=0 from hτq] using hβq
  have hβc : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ β := hE.comp (contDiff_const.add (euc4IncR_A6.contDiff : ContDiff ℝ ∞ (euc4IncR_A6 : Euc 2→Euc4))).contMDiff
  have hec : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞
      (chartAt Euc4 (β (τ q))) (β (τ q)) :=
    (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=β (τ q))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
  have hβdiff : DifferentiableAt ℝ (chartAt Euc4 (β (τ q)) ∘ β) (τ q) :=
    (contMDiffAt_iff_contDiffAt.mp (hec.comp _ hβc.contMDiffAt)).differentiableAt (by simp)
  have hdet : LinearMap.det (fderiv ℝ τ q).toLinearMap≠0 := by
    rw [hτfd]; exact (det_ne_zero_iff_bijective _).mpr hTb
  calc manifoldTransverseSign4D orient f a y q = manifoldTransverseSign4D orient a f q y :=
      (manifoldTransverseSign4D_swap_s3b orient hmeet).symm
    _ = manifoldTransverseSign4D orient (β ∘ τ) f q y :=
      step3_guide_signCongr orient heq (Filter.EventuallyEq.rfl : f=ᶠ[𝓝 y] f)
    _ = _ := by
      rw [manifoldTransverseSign4D_comp_diffeo_left orient hβdiff (hτc.differentiableAt (by simp)) hdet,hτfd,hτq]
      rw [manifoldTransverseSign4D_swap_s3b orient (hmeet.trans hβ0.symm)]

end

/-- The pullback transverse determinant against a vertical guide plane is
exactly the horizontal block determinant. -/
theorem step3Guide_horizontal_det (H : Euc4→Euc4)
    (hH : DifferentiableAt ℝ H (0:Euc4)) (x : Euc4) :
    LinearMap.det (transverseDiffMap (rfl : 2+2=4) (H ∘ euc4IncL_A6)
      (fun v : Euc 2=>x+euc4IncR_A6 v) 0 0).toLinearMap =
      LinearMap.det (euc4PrjL_A6.comp ((fderiv ℝ H 0).comp euc4IncL_A6)).toLinearMap := by
  let h22 : 2+2=4 := rfl
  let L := (fderiv ℝ H 0).comp euc4IncL_A6
  let P := euc4PrjL_A6.comp L
  let B := euc4PrjR_A6.comp L
  let eP := prodEucEquiv h22
  let A := transverseDiffMap h22 (H ∘ euc4IncL_A6) (fun v : Euc 2=>x+euc4IncR_A6 v) 0 0
  have hfd₁ : fderiv ℝ (H ∘ euc4IncL_A6) 0=L := by
    have h := hH.hasFDerivAt
    have h' : HasFDerivAt H (fderiv ℝ H 0) (euc4IncL_A6 0) := by simpa only [map_zero] using h
    exact (h'.comp 0 euc4IncL_A6.hasFDerivAt).fderiv
  have hfd₂ : fderiv ℝ (fun v : Euc 2=>x+euc4IncR_A6 v) 0=euc4IncR_A6 :=
    (step3_guideVertical_deriv x).fderiv
  let J := eP.symm.toContinuousLinearMap.comp (A.comp eP.toContinuousLinearMap)
  have heP (z : Euc4) : eP.symm z = euc4ToEuc2Prod z := by
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  have hJ (w v : Euc 2) : J (w,v)=(P w,B w+(ContinuousLinearMap.id ℝ (Euc 2)) v) := by
    change eP.symm (A (eP (w,v))) = _
    have hA : A (eP (w,v))=L w+euc4IncR_A6 v := by
      change (fderiv ℝ (H ∘ euc4IncL_A6) 0) (projLeft h22 (eP (w,v))) +
        (fderiv ℝ (fun v : Euc 2=>x+euc4IncR_A6 v) 0) (projRight h22 (eP (w,v))) = _
      rw [hfd₁,hfd₂]
      have hL : projLeft h22 (eP (w,v))=w := congrArg Prod.fst (eP.symm_apply_apply (w,v))
      have hR : projRight h22 (eP (w,v))=v := congrArg Prod.snd (eP.symm_apply_apply (w,v))
      rw [hL,hR]
    rw [hA,map_add,heP,heP]
    change euc4ToEuc2Prod (L w) + euc4ToEuc2Prod (euc2ProdToEuc4 (0,v)) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    apply Prod.ext <;> simp [P,B,euc4PrjL_A6,euc4PrjR_A6,euc4ToEuc2ProdCLE_A6]
  have hd : LinearMap.det J.toLinearMap=LinearMap.det A.toLinearMap := by
    change LinearMap.det (eP.symm.toLinearEquiv.toLinearMap.comp (A.toLinearMap.comp eP.toLinearEquiv.toLinearMap)) = _
    exact LinearMap.det_conj A.toLinearMap eP.symm.toLinearEquiv
  change LinearMap.det A.toLinearMap=LinearMap.det P.toLinearMap
  rw [←hd,step3_horizontal_transverse_det P B (ContinuousLinearMap.id ℝ (Euc 2)) J hJ]
  simp

section HorizontalSign
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  (orient : SmoothOrientation4D M) {U : Set Euc4} (hU : IsOpen U)
  (E : Euc4→M) (hE : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E U)
  (e : OpenPartialHomeomorph M Euc4) (he : e∈IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ M)
  (hsrc : E '' U ⊆ e.source) (hinv : ∀ z∈U,e (E z)=z)

include hU hE he hsrc hinv

/-- Sign identity against the actual vertical guide chart. The only
remaining orientation factor is the maximal-atlas guide chart's sign,
which is constant on its connected guide. -/
theorem step3Guide_horizontal_sign
    (F : Euc4→M) (H : Euc4→Euc4) (hH : ContDiffAt ℝ ∞ H 0)
    (hF : F=ᶠ[𝓝 (0:Euc4)] E ∘ H)
    (x : Euc4) (hx : x∈U) (hH0 : H 0=x) :
    let P := euc4PrjL_A6.comp ((fderiv ℝ H 0).comp euc4IncL_A6)
    manifoldTransverseSign4D orient (F ∘ euc4IncL_A6) (fun v : Euc 2=>E (x+euc4IncR_A6 v)) 0 0 =
      orient.chartSign e (E x) * (if 0<LinearMap.det P.toLinearMap then (1:ℤ)
        else if LinearMap.det P.toLinearMap<0 then -1 else 0) := by
  intro P
  let α := H ∘ euc4IncL_A6
  let β := fun v : Euc 2=>x+euc4IncR_A6 v
  have hα : ContDiffAt ℝ ∞ α 0 := by
    have h : ContDiffAt ℝ ∞ H (euc4IncL_A6 0) := by simpa only [map_zero] using hH
    exact h.comp _ euc4IncL_A6.contDiff.contDiffAt
  have hβ : ContDiffAt ℝ ∞ β 0 := (contDiff_const.add (euc4IncR_A6.contDiff : ContDiff ℝ ∞ (euc4IncR_A6 : Euc 2→Euc4))).contDiffAt
  have heq : α 0=β 0 := by simp [α,β,hH0]
  have hα0 : α 0=x := by simp [α,hH0]
  have hFα : F ∘ euc4IncL_A6=ᶠ[𝓝 (0:Euc 2)] E ∘ α := by
    have ht : Tendsto euc4IncL_A6 (𝓝 (0:Euc 2)) (𝓝 (0:Euc4)) := by
      have hc : ContinuousAt euc4IncL_A6 (0:Euc 2) := euc4IncL_A6.continuous.continuousAt
      simpa only [ContinuousAt,map_zero] using hc
    filter_upwards [ht.eventually hF] with u hu
    exact hu
  change manifoldTransverseSign4D orient (F ∘ euc4IncL_A6) (E ∘ β) 0 0 = _
  rw [step3_guide_signCongr orient hFα (Filter.EventuallyEq.rfl : (E ∘ β)=ᶠ[𝓝 (0:Euc 2)] E ∘ β)]
  rw [step3_manifoldTransverseSign_chart_pushforward orient he hU hsrc hinv hE hα hβ heq (hα0.symm ▸ hx),hα0]
  unfold transverseSign
  rw [step3Guide_horizontal_det H (hH.differentiableAt (by simp)) x]

end HorizontalSign

/-- If the two actual cap crossings have equal nonzero signed intersection
with the vertical guide sheet, the two horizontal cap derivatives have
compatible determinant signs. The chart orientation cancels because the
entire guide axis is connected. -/
theorem step3Guide_horizontal_sameSign
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {U : Set Euc4} (hU : IsOpen U)
    (E : Euc4→M) (hE : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E U)
    (hEbij : ∀ z∈U,Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)) (hEi : Set.InjOn E U)
    (haxis : step3GuideAxis⊆U)
    (F₀ F₁ : Euc4→M) (H₀ H₁ : Euc4→Euc4)
    (hH₀ : ContDiffAt ℝ ∞ H₀ 0) (hH₁ : ContDiffAt ℝ ∞ H₁ 0)
    (hF₀ : F₀=ᶠ[𝓝 (0:Euc4)] E ∘ H₀) (hF₁ : F₁=ᶠ[𝓝 (0:Euc4)] E ∘ H₁)
    (hH₀0 : H₀ 0=step3GuideAxisParam (-1)) (hH₁0 : H₁ 0=step3GuideAxisParam 1)
    (hs0 : manifoldTransverseSign4D orient (F₀ ∘ euc4IncL_A6)
      (fun v:Euc 2=>E (step3GuideAxisParam (-1)+euc4IncR_A6 v)) 0 0 ≠ 0)
    (hs : manifoldTransverseSign4D orient (F₀ ∘ euc4IncL_A6)
      (fun v:Euc 2=>E (step3GuideAxisParam (-1)+euc4IncR_A6 v)) 0 0 =
      manifoldTransverseSign4D orient (F₁ ∘ euc4IncL_A6)
      (fun v:Euc 2=>E (step3GuideAxisParam 1+euc4IncR_A6 v)) 0 0) :
    0 < LinearMap.det (euc4PrjL_A6.comp ((fderiv ℝ H₀ 0).comp euc4IncL_A6)).toLinearMap *
        LinearMap.det (euc4PrjL_A6.comp ((fderiv ℝ H₁ 0).comp euc4IncL_A6)).toLinearMap := by
  obtain ⟨e,he,htarget,hsource,heinv,_⟩ := exists_step3_maximalAtlas_of_regularChart hU E hE hEbij hEi
  have hsub : E '' U⊆e.source := hsource.symm.subset
  let x₀ := step3GuideAxisParam (-1)
  let x₁ := step3GuideAxisParam 1
  have hx₀ : x₀∈step3GuideAxis := ⟨-1,by norm_num,rfl⟩
  have hx₁ : x₁∈step3GuideAxis := ⟨1,by norm_num,rfl⟩
  have hcon : IsPreconnected step3GuideAxis := isPreconnected_Icc.image step3GuideAxisParam
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> first | exact continuous_const | exact continuous_id)).continuousOn
  have hEc : IsPreconnected (E '' step3GuideAxis) := hcon.image E (hE.continuousOn.mono haxis)
  have hsc : E '' step3GuideAxis⊆e.source := (Set.image_mono haxis).trans hsub
  have hsame := orient_chartSign_const_of_isPreconnected orient he hEc hsc
    (show E x₀∈E '' step3GuideAxis from ⟨x₀,hx₀,rfl⟩)
    (show E x₁∈E '' step3GuideAxis from ⟨x₁,hx₁,rfl⟩)
  have hσ := orient.chartSign_eq_pm_one e he (E x₁) (hsc ⟨_,hx₁,rfl⟩)
  have hsign₀ := step3Guide_horizontal_sign orient hU E hE e he hsub heinv F₀ H₀ hH₀ hF₀ x₀ (haxis hx₀) hH₀0
  have hsign₁ := step3Guide_horizontal_sign orient hU E hE e he hsub heinv F₁ H₁ hH₁ hF₁ x₁ (haxis hx₁) hH₁0
  dsimp only at hsign₀ hsign₁
  rw [hsign₀,hsame] at hs0
  rw [hsign₀,hsign₁,hsame] at hs
  let d₀ := LinearMap.det (euc4PrjL_A6.comp ((fderiv ℝ H₀ 0).comp euc4IncL_A6)).toLinearMap
  let d₁ := LinearMap.det (euc4PrjL_A6.comp ((fderiv ℝ H₁ 0).comp euc4IncL_A6)).toLinearMap
  change 0<d₀*d₁
  have hd₀ : d₀≠0 := by intro h; change orient.chartSign e (E x₁)*(if 0<d₀ then (1:ℤ) else if d₀<0 then -1 else 0)≠0 at hs0; simp [h] at hs0
  have hd₁ : d₁≠0 := by
    intro h
    change orient.chartSign e (E x₁)*(if 0<d₀ then (1:ℤ) else if d₀<0 then -1 else 0) =
      orient.chartSign e (E x₁)*(if 0<d₁ then (1:ℤ) else if d₁<0 then -1 else 0) at hs
    apply hs0
    simpa only [h,lt_self_iff_false,ite_false,mul_zero] using hs
  change orient.chartSign e (E x₁)*(if 0<d₀ then (1:ℤ) else if d₀<0 then -1 else 0) =
      orient.chartSign e (E x₁)*(if 0<d₁ then (1:ℤ) else if d₁<0 then -1 else 0) at hs
  rcases lt_or_gt_of_ne hd₀ with h₀|h₀ <;> rcases lt_or_gt_of_ne hd₁ with h₁|h₁
  · exact mul_pos_of_neg_of_neg h₀ h₁
  · rcases hσ with hσ|hσ <;> simp [hσ,h₀,h₁,h₀.not_gt] at hs
  · rcases hσ with hσ|hσ <;> simp [hσ,h₀,h₁,h₁.not_gt] at hs
  · exact mul_pos h₀ h₁

#print axioms step3GuideSheet_transition
#print axioms step3GuideSheet_transverse_iff
#print axioms step3GuideSheet_sign_relation
#print axioms step3Guide_horizontal_sign
#print axioms step3Guide_horizontal_sameSign
end Poincare4DModern.Outer
