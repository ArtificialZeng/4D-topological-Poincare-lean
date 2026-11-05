import SuspensionFinalRegularityTarget
import NativeEndFlow
import NativeEndHorizontalSeed

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSuspensionFinalRegularity
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport NativeJointSuspension
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualJointGlobalRegularFamily
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


open BoundaryCompatibleSeed DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {H : CappedCylinder (U:Set P)×ℝ→ℝ} {ε : ℝ}

-- The ACTUAL final field rate follows the literal H1 identity.
omit [T2Space P] in
theorem final_spatial_rate (S : GeneralComparisonSuspension U H ε)
    (g : CappedCylinder (U:Set P)→ℝ) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α : ℝ) (hone : ∀x,H (x,1)=g x-α)
    (x : CappedCylinder (U:Set P)) (hx : g x=α) :
    (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (S.normalized.V (x,1)) : ℝ)= -1 := by
  have hz : |H (x,1)|≤2*ε ∧ (1:ℝ)∈Icc 0 1 := by
    rw [hone x,hx,sub_self,abs_zero]
    exact ⟨by linarith [S.positive],⟨zero_le_one,le_rfl⟩⟩
  have hr := S.normalized.rate (x,1) hz
  have hfun : (fun y=>H (y,1))=g-(fun _=>α) := funext hone
  rw [hfun,mfderiv_sub (hg.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mfderiv_const,sub_zero] at hr
  exact hr

-- A genuine native tangent lift gives a noncritical physical-end restriction.
omit [T2Space P] in
theorem productEnd_noncritical_of_rate
    {B : Type} [TopologicalSpace B] [ChartedSpace Euclidean4 B]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ B]
    (e : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) nativeModel
      (B×unitInterval) (CappedCylinder (U:Set P)) ∞)
    (V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _)))
    (hheight : ∀q∈e.source,height U (e q)=(q.2:ℝ))
    (τ : unitInterval) (hsource : ∀p : B,(p,τ)∈e.source)
    (htan : ∀p : B,(mfderiv nativeModel 𝓘(ℝ,ℝ) (height U)
      (e (p,τ)) (V (e (p,τ))) : ℝ)=0)
    (g : CappedCylinder (U:Set P)→ℝ) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : B) (hrate : (mfderiv nativeModel 𝓘(ℝ,ℝ) g (e (p,τ)) (V (e (p,τ))) : ℝ)= -1) :
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : B=>g (e (x,τ))) p := by
  have hh : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (height U) :=
    contMDiff_subtypeVal_Icc.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (U:=CappedBoundary.cappedOpen U)))
  obtain ⟨w,_hw,hpush⟩ := NativeFlow.exists_product_end_trace e V hV (height U) hh
    hheight τ hsource htan
  have hm : MDifferentiableAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (g ∘ e) (p,τ) :=
    (hg.mdifferentiableAt (by simp)).comp (p,τ) (e.mdifferentiableAt (by simp) (hsource p))
  have hprod := congrArg
    (fun D : TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (p,τ)→L[ℝ]ℝ=>D (w p,0))
    (mfderiv_comp (p,τ) (hg.mdifferentiableAt (by simp))
      (e.mdifferentiableAt (by simp) (hsource p)))
  have hslice : (mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
      (fun x : B=>g (e (x,τ))) p (w p) : ℝ)=
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
        (g ∘ e) (p,τ) (w p,0) : ℝ) := by
    have hs := congrArg (fun D : TangentSpace 𝓘(ℝ,Euclidean4) p→L[ℝ]ℝ=>D (w p))
      (mfderiv_comp p hm (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
    convert! hs using 1
    simp only [id_eq,mfderiv_prod_left]
    rfl
  have hbaseRate : (mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
      (fun x : B=>g (e (x,τ))) p (w p) : ℝ)= -1 := by
    calc
      _=(mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
        (g ∘ e) (p,τ) (w p,0) : ℝ) := hslice
      _=(mfderiv nativeModel 𝓘(ℝ,ℝ) g (e (p,τ))
        (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) nativeModel e (p,τ) (w p,0)) : ℝ) := hprod
      _=_ := congrArg (fun v=> (mfderiv nativeModel 𝓘(ℝ,ℝ) g (e (p,τ)) v : ℝ)) (hpush p)
      _= -1 := hrate
  intro hc
  change mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun x : B=>g (e (x,τ))) p=0 at hc
  rw [hc] at hbaseRate
  norm_num at hbaseRate
  exact (one_ne_zero : (1 : ℝ)≠0) hbaseRate

/-- All three physical strata are derived from the SAME actual suspension. -/
theorem suspensionFinalRegularityTarget_holds : suspensionFinalRegularityTarget := by
  intro P _ _ _ _ U H ε S g hg α hone
  let V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x :=
    fun x=>S.normalized.V (x,1)
  have hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _)) :=
    S.normalized.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨?_,?_,?_⟩
  · intro x hx hc
    have hr := final_spatial_rate S g hg α hone x hx
    change mfderiv nativeModel 𝓘(ℝ,ℝ) g x=0 at hc
    rw [hc] at hr
    norm_num at hr
    exact (one_ne_zero : (1 : ℝ)≠0) hr
  · intro p hp
    let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
    let e := (openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
      ⟨bottom (U:Set P) p⟩).symm
    have hval (q : P×unitInterval) (hq : q∈e.source) : (e q).val=q := e.left_inv hq
    have hsrc (x : P) : (x,0)∈e.source := by
      change (x,0)∈(openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
        ⟨bottom (U:Set P) p⟩).target
      rw [openSubtypePartialDiffeomorph_target]
      exact Or.inl zero_lt_one
    have hend (x : P) : e (x,0)=bottom (U:Set P) x := Subtype.ext (hval _ (hsrc x))
    have htan (x : P) : (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U)
        (e (x,0)) (V (e (x,0))) : ℝ)=0 := by
      rw [hend]
      exact S.normalized.tangent_ends (bottom (U:Set P) x,1) (Or.inl ⟨x,rfl⟩)
    have hr : (mfderiv nativeModel 𝓘(ℝ,ℝ) g (e (p,0)) (V (e (p,0))) : ℝ)= -1 := by
      rw [hend]
      exact final_spatial_rate S g hg α hone _ hp
    have hn := productEnd_noncritical_of_rate e V hV
      (fun q hq=>congrArg (fun z : P×unitInterval=>(z.2:ℝ)) (hval q hq))
      0 hsrc htan g hg p hr
    simpa only [hend] using hn
  · intro p hp
    let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
    let eA := DifferentialGeometry.Topology.PartialDiffeomorph.prod
      (openSubtypePartialDiffeomorph (𝓘(ℝ,Euclidean4)) U ⟨p⟩)
      (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).toPartialDiffeomorph
    let eB := (openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
      ⟨top (U:Set P) p⟩).symm
    let e := eA.trans eB
    have hsrc (q : U×unitInterval) : q∈e.source := by
      change q∈eA.source ∧ eA q∈eB.source
      refine ⟨⟨mem_univ _,mem_univ _⟩,?_⟩
      change (q.1.val,q.2)∈(openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
        ⟨top (U:Set P) p⟩).target
      rw [openSubtypePartialDiffeomorph_target]
      exact Or.inr q.1.property
    have hval (q : U×unitInterval) : (e q).val=(q.1.val,q.2) := eB.left_inv (hsrc q).2
    have hend (x : U) : e (x,1)=top (U:Set P) x := Subtype.ext (hval _)
    let _ : IsManifold 𝓘(ℝ,Euclidean4) ∞ U :=
      { U.instHasGroupoid (contDiffGroupoid ∞ 𝓘(ℝ,Euclidean4)) with }
    have htan (x : U) : (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U)
        (e (x,1)) (V (e (x,1))) : ℝ)=0 := by
      rw [hend]
      exact S.normalized.tangent_ends (top (U:Set P) x,1) (Or.inr ⟨x,rfl⟩)
    have hr : (mfderiv nativeModel 𝓘(ℝ,ℝ) g (e (p,1)) (V (e (p,1))) : ℝ)= -1 := by
      rw [hend]
      exact final_spatial_rate S g hg α hone _ hp
    have hn := productEnd_noncritical_of_rate e V hV
      (fun q _=>congrArg (fun z : P×unitInterval=>(z.2:ℝ)) (hval q))
      1 (fun x=>hsrc (x,1)) htan g hg p hr
    simpa only [hend] using hn

/-- The literal actual normalized family internally supplies H1=g-alpha. -/
theorem normalizedFinalRegularityTarget_holds : normalizedFinalRegularityTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c ρ N F A S hg
  apply suspensionFinalRegularityTarget_holds P U (normalizedFamily A) (A.b/200) S g hg (c+A.b/4)
  intro x
  rw [normalizedFamily_one]
  ring

#print axioms final_spatial_rate
#print axioms productEnd_noncritical_of_rate
#print axioms suspensionFinalRegularityTarget_holds
#print axioms normalizedFinalRegularityTarget_holds
end Poincare4D.ActualSuspensionFinalRegularity
