import NativeFlowUniqueness

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.NativeFlow

section End
variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {J : ModelWithCorners ℝ E H} [IsManifold J ∞ X]

/-- The actual tangency equation derives a smooth field on the end base.
Its lifted derivative pushes forward to the given native ambient field. -/
theorem exists_product_end_trace
    (e : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) J (P×unitInterval) X ∞)
    (V : (x:X)→TangentSpace J x)
    (hV : ContMDiff J J.tangent ∞ (fun x=>(⟨x,V x⟩ : TangentBundle J X)))
    (height : X→ℝ) (hh : ContMDiff J 𝓘(ℝ,ℝ) ∞ height)
    (hheight : ∀q∈e.source,height (e q)=(q.2:ℝ))
    (τ:unitInterval) (hsource:∀p:P,(p,τ)∈e.source)
    (htan:∀p:P,NormedSpace.fromTangentSpace (height (e (p,τ)))
      (mfderiv J 𝓘(ℝ,ℝ) height (e (p,τ)) (V (e (p,τ))))=0)
    : ∃w:(p:P)→TangentSpace (𝓘(ℝ,Euclidean4)) p,
      ContMDiff (𝓘(ℝ,Euclidean4)) (𝓘(ℝ,Euclidean4)).tangent ∞
        (fun p=>(⟨p,w p⟩ : TangentBundle (𝓘(ℝ,Euclidean4)) P)) ∧
      ∀p,mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) J e (p,τ) (w p,0)=V (e (p,τ)) := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let W := VectorField.mpullback I J e V
  have hpush (q:P×unitInterval) (hq:q∈e.source) :
      mfderiv I J e q (W q)=V (e q) :=
    (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph e
      (by simp) hq).self_apply_inverse _
  have hW (q:P×unitInterval) (hq:q∈e.source) :
      ContMDiffAt I I.tangent ∞ (fun q=>(⟨q,W q⟩ : TangentBundle I (P×unitInterval))) q :=
    DifferentialGeometry.VectorField.contMDiffAt_mpullback_partialDiffeomorph e
      (by simp) hq hV.contMDiffAt
  have hnormal (p:P) : (W (p,τ)).2=0 := by
    let q : P×unitInterval := (p,τ)
    have heq : height ∘ e =ᶠ[𝓝 q] (fun q:P×unitInterval=>(q.2:ℝ)) := by
      filter_upwards [e.open_source.mem_nhds (hsource p)] with z hz
      exact hheight z hz
    have heqd : (mfderiv I 𝓘(ℝ,ℝ) (height ∘ e) q : TangentSpace I q→L[ℝ]ℝ)=
        mfderiv I 𝓘(ℝ,ℝ) (fun q:P×unitInterval=>(q.2:ℝ)) q := heq.mfderiv_eq
    have hc := congrArg (fun A:TangentSpace I q→L[ℝ]ℝ=>A (W q))
      (mfderiv_comp q (hh.mdifferentiableAt (by simp))
        (e.mdifferentiableAt (by simp) (hsource p)))
    have hz : (mfderiv I 𝓘(ℝ,ℝ) (fun q:P×unitInterval=>(q.2:ℝ)) q (W q):ℝ)=0 := by
      have hh0 := hc.trans ((congrArg
        (fun w:TangentSpace J (e q)=>(mfderiv J 𝓘(ℝ,ℝ) height (e q) w:ℝ))
        (hpush q (hsource p))).trans (htan p))
      exact (congrArg (fun A:TangentSpace I q→L[ℝ]ℝ=>A (W q)) heqd).symm.trans hh0
    have hs := congrArg (fun A:TangentSpace I q→L[ℝ]ℝ=>A (W q))
      (mfderiv_comp q ((contMDiff_subtypeVal_Icc (n:=1)).mdifferentiableAt (by simp))
        (mdifferentiableAt_snd (I:=𝓘(ℝ,Euclidean4)) (I':=𝓡∂ 1)))
    have hsval : (mfderiv I 𝓘(ℝ,ℝ) (fun q:P×unitInterval=>(q.2:ℝ)) q (W q):ℝ)=
        (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t:unitInterval=>(t:ℝ)) τ (W q).2:ℝ) := by
      convert! hs using 1
      change _ = mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t:unitInterval=>(t:ℝ)) τ
        (mfderiv I (𝓡∂ 1) Prod.snd q (W q))
      congr 1
      exact (congrArg (fun A : TangentSpace I q →L[ℝ] TangentSpace (𝓡∂ 1) τ => A (W q))
        (mfderiv_snd (I:=𝓘(ℝ,Euclidean4)) (I':=𝓡∂ 1) (x:=q))).symm
    apply (isImmersionOfComplement_subtypeVal_Icc (x:=0) (y:=1) (n:=1)).mfderiv_injective
      (by norm_num) τ
    exact (hsval.symm.trans hz).trans (map_zero _).symm
  let w : (x:P)→TangentSpace (𝓘(ℝ,Euclidean4)) x := fun x=>(W (x,τ)).1
  have hw : ContMDiff (𝓘(ℝ,Euclidean4)) (𝓘(ℝ,Euclidean4)).tangent ∞
      (fun x=>(⟨x,w x⟩ : TangentBundle (𝓘(ℝ,Euclidean4)) P)) := by
    intro x
    exact contMDiffAt_fst.comp x
      (contMDiff_equivTangentBundleProd.contMDiffAt.comp x
        ((hW (x,τ) (hsource x)).comp x (contMDiffAt_id.prodMk contMDiffAt_const)))
  refine ⟨w,hw,?_⟩
  intro p
  have he : (w p,0)=W (p,τ) := Prod.ext rfl (hnormal p).symm
  exact (congrArg (mfderiv I J e (p,τ)) he).trans (hpush _ (hsource p))

/-- Genuine native integral curves at a product end, derived from its
smooth trace field. No native flow existence is assumed. -/
theorem exists_integralCurveAt_product_end
    (e : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) J (P×unitInterval) X ∞)
    (V : (x:X)→TangentSpace J x)
    (hV : ContMDiff J J.tangent ∞ (fun x=>(⟨x,V x⟩ : TangentBundle J X)))
    (height : X→ℝ) (hh : ContMDiff J 𝓘(ℝ,ℝ) ∞ height)
    (hheight : ∀q∈e.source,height (e q)=(q.2:ℝ))
    (τ:unitInterval) (hsource:∀p:P,(p,τ)∈e.source)
    (htan:∀p:P,NormedSpace.fromTangentSpace (height (e (p,τ)))
      (mfderiv J 𝓘(ℝ,ℝ) height (e (p,τ)) (V (e (p,τ))))=0)
    (p:P) :
    ∃γ:ℝ→X,γ 0=e (p,τ) ∧ IsMIntegralCurveAt γ V 0 ∧
      ∀t:ℝ,γ t∈e '' (univ ×ˢ {τ}) := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  obtain ⟨w,hw,hpush⟩ := exists_product_end_trace e V hV height hh hheight τ hsource htan
  obtain ⟨γ,hγ0,hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (I:=𝓘(ℝ,Euclidean4)) 0
    ((hw.of_le (by simp : (1:WithTop ℕ∞)≤∞)).contMDiffAt (x:=p))
    BoundarylessManifold.isInteriorPoint
  refine ⟨fun t=>e (γ t,τ),congrArg (fun x=>e (x,τ)) hγ0,?_,
    fun t=>⟨(γ t,τ),⟨mem_univ _,rfl⟩,rfl⟩⟩
  filter_upwards [hγ] with t ht
  have hconst : HasMFDerivAt 𝓘(ℝ,ℝ) (𝓡∂ 1) (fun _:ℝ=>τ) t 0 :=
    hasMFDerivAt_const τ t
  have hc := (e.mdifferentiableAt (by simp) (hsource (γ t))).hasMFDerivAt.comp t
    (ht.prodMk hconst)
  apply hc.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  let r : ℝ := a
  change mfderiv I J e (γ t,τ) (r • w (γ t),0) = r • V (e (γ t,τ))
  have he : (r • w (γ t),(0:TangentSpace (𝓡∂ 1) τ))=r • (w (γ t),(0:TangentSpace (𝓡∂ 1) τ)) := by simp
  exact (congrArg (mfderiv I J e (γ t,τ)) he).trans
    ((map_smul _ _ _).trans (congrArg (fun v=>r • v) (hpush (γ t))))

/-- Joint smooth dependence in time and initial END point, proved by local
ODE on the derived trace field and the actual product-end inclusion. This
does not assert joint dependence for initial points approaching the end
from the interior of X. -/
theorem exists_joint_integralCurves_product_end
    (e : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) J (P×unitInterval) X ∞)
    (V : (x:X)→TangentSpace J x)
    (hV : ContMDiff J J.tangent ∞ (fun x=>(⟨x,V x⟩ : TangentBundle J X)))
    (height : X→ℝ) (hh : ContMDiff J 𝓘(ℝ,ℝ) ∞ height)
    (hheight : ∀q∈e.source,height (e q)=(q.2:ℝ))
    (τ:unitInterval) (hsource:∀p:P,(p,τ)∈e.source)
    (htan:∀p:P,NormedSpace.fromTangentSpace (height (e (p,τ)))
      (mfderiv J 𝓘(ℝ,ℝ) height (e (p,τ)) (V (e (p,τ))))=0)
    (p:P) :
    ∃O:Set P,IsOpen O ∧ p∈O ∧ ∃T:ℝ,0<T ∧ ∃Φ:P→ℝ→X,
      (∀x∈O,Φ x 0=e (x,τ)) ∧
      ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euclidean4))) J ∞
        (fun q:ℝ×P=>Φ q.2 q.1) (Ioo (-T) T ×ˢ O) ∧
      (∀x∈O,∀t∈Ioo (-T) T,HasMFDerivAt 𝓘(ℝ,ℝ) J (Φ x) t
        ((1:ℝ→L[ℝ]ℝ).smulRight (V (Φ x t)))) ∧
      ∀x t,Φ x t∈e '' (univ ×ˢ {τ}) := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  obtain ⟨w,hw,hpush⟩ := exists_product_end_trace e V hV height hh hheight τ hsource htan
  have htime : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euclidean4)))
      (𝓘(ℝ,Euclidean4)).tangent ∞
      (fun q:ℝ×P=>(⟨q.2,w q.2⟩ : TangentBundle (𝓘(ℝ,Euclidean4)) P)) :=
    hw.comp contMDiff_snd
  obtain ⟨O,hO,hp,T,hT,Φ,hinit,hsm,hderiv⟩ :=
    DifferentialGeometry.Analysis.ODE.local_flow_jointSmooth_and_integralCurve
      (fun _:ℝ=>w) htime 0 p
  simp only [zero_sub,zero_add] at hsm hderiv
  refine ⟨O,hO,hp,T,hT,fun x t=>e (Φ x t,τ),?_,?_,?_,
    fun x t=>⟨(Φ x t,τ),⟨mem_univ _,rfl⟩,rfl⟩⟩
  · intro x hx
    exact congrArg (fun y=>e (y,τ)) (hinit x hx)
  · intro q hq
    exact (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (hsource (Φ q.2 q.1)))).comp_contMDiffWithinAt q
      ((hsm q hq).prodMk contMDiffWithinAt_const)
  · intro x hx t ht
    have hconst : HasMFDerivAt 𝓘(ℝ,ℝ) (𝓡∂ 1) (fun _:ℝ=>τ) t 0 :=
      hasMFDerivAt_const τ t
    have hc := (e.mdifferentiableAt (by simp) (hsource (Φ x t))).hasMFDerivAt.comp t
      ((hderiv x hx t ht).prodMk hconst)
    apply hc.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    let r : ℝ := a
    change mfderiv I J e (Φ x t,τ) (r • w (Φ x t),0) = r • V (e (Φ x t,τ))
    have he : (r • w (Φ x t),(0:TangentSpace (𝓡∂ 1) τ))=r • (w (Φ x t),(0:TangentSpace (𝓡∂ 1) τ)) := by simp
    exact (congrArg (mfderiv I J e (Φ x t,τ)) he).trans
      ((map_smul _ _ _).trans (congrArg (fun v=>r • v) (hpush (Φ x t))))
end End
end Poincare4D.NativeFlow
