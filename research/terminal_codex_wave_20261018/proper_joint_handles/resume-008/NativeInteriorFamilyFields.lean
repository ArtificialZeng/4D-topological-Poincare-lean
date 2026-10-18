import ActualNativeRoundedAttachments
import InteriorRegularSlabField
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeComparisonTransport
open DifferentialGeometry.Topology.Morse

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]

omit [IsManifold I ∞ X] in
/-- The differential in a purely spatial direction is the differential of
its actual time slice. This is valid in the original boundary model. -/
theorem spatial_rate
    (F : X×ℝ→ℝ) (hF : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F)
    (z : X×ℝ) (v : TangentSpace I z.1) :
    (mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) F z (v,0) : ℝ) =
      mfderiv I 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 v := by
  have hc := mfderiv_comp z.1 (hF.mdifferentiableAt (by simp))
    ((mdifferentiableAt_id (I:=I)).prodMk
      (mdifferentiableAt_const (I:=I) (I':=𝓘(ℝ,ℝ)) (c:=z.2)))
  have hv : mfderiv I (I.prod 𝓘(ℝ,ℝ)) (fun x:X=>(x,z.2)) z.1 v=(v,0) := by
    erw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,
      mfderiv_id, mfderiv_const]
    rfl
  have hh := congrArg (fun A : TangentSpace I z.1→L[ℝ]ℝ=>A v) hc
  change (mfderiv I 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 v : ℝ) =
    mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) F z
      (mfderiv I (I.prod 𝓘(ℝ,ℝ)) (fun x:X=>(x,z.2)) z.1 v) at hh
  rw [hv] at hh
  exact hh.symm

/-- A true local field on the actual product model, with exactly zero time
component, constructed at a spatially regular interior point. -/
theorem exists_interior_family_field
    (F : X×ℝ→ℝ) (hF : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F)
    (x : X) (s : ℝ) (hx : I.IsInteriorPoint x)
    (hreg : ¬IsCriticalPointAt I (fun y=>F (y,s)) x) :
    ∃ O : Set (X×ℝ), (x,s)∈O ∧ IsOpen O ∧ O⊆I.interior X ×ˢ univ ∧
      ∃ Z : (z:X×ℝ)→TangentSpace (I.prod 𝓘(ℝ,ℝ)) z,
        ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)).tangent ∞
          (fun z=>(⟨z,Z z⟩ : TangentBundle (I.prod 𝓘(ℝ,ℝ)) (X×ℝ))) O ∧
        (∀z∈O,(Z z).2=0) ∧
        ∀z∈O,(mfderiv I 𝓘(ℝ,ℝ) (fun y=>F (y,z.2)) z.1 (Z z).1 : ℝ)=-1 := by
  obtain ⟨d,hxd,hdint,_hd,_hdi⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hx
  let ep := DifferentialGeometry.Topology.PartialDiffeomorph.prod d
    (Diffeomorph.refl 𝓘(ℝ,ℝ) ℝ ∞).toPartialDiffeomorph
  let e : PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E×ℝ) (X×ℝ) (E×ℝ) ∞ :=
    { toPartialEquiv := ep.toPartialEquiv
      open_source := ep.open_source
      open_target := ep.open_target
      contMDiffOn_toFun := by
        rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
        exact ep.contMDiffOn
      contMDiffOn_invFun := by
        rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
        exact ep.symm.contMDiffOn }
  let q : E×ℝ→ℝ := F ∘ e.symm
  have hq : ContDiffOn ℝ ∞ q e.target :=
    contMDiffOn_iff_contDiffOn.mp
      ((hF.contMDiffOn (s:=univ)).comp e.symm.contMDiffOn (fun _ _=>mem_univ _))
  have hxe : (x,s)∈e.source := ⟨hxd,mem_univ _⟩
  have hqx : ContDiffAt ℝ ∞ q (e (x,s)) :=
    hq.contDiffAt (e.open_target.mem_nhds (e.map_source hxe))
  have hslice : ContDiffAt ℝ ∞ (fun y:E=>q (y,s)) (d x) :=
    ContDiffAt.comp (g:=q) (f:=fun y:E=>(y,s)) (d x) hqx
      (contDiffAt_id.prodMk contDiffAt_const)
  have hqn : fderiv ℝ (fun y:E=>q (y,s)) (d x)≠0 := by
    intro hz
    apply hreg
    have heq : (fun y=>F (y,s)) =ᶠ[𝓝 x] (fun y:E=>q (y,s)) ∘ d := by
      filter_upwards [d.open_source.mem_nhds hxd] with y hy
      exact congrArg (fun z=>F (z,s)) (d.left_inv hy).symm
    rw [IsCriticalPointAt,heq.mfderiv_eq,
      mfderiv_comp x (hslice.differentiableAt (by simp)).mdifferentiableAt
        (d.mdifferentiableAt (by simp) hxd),mfderiv_eq_fderiv,hz]
    rfl
  obtain ⟨v,hv⟩ : ∃v:E,fderiv ℝ (fun y:E=>q (y,s)) (d x) v≠0 := by
    by_contra! h
    apply hqn
    ext v
    exact h v
  have hvfull : fderiv ℝ q (e (x,s)) (v,0)≠0 := by
    have hc := fderiv_comp (𝕜:=ℝ) (g:=q) (f:=fun y:E=>(y,s)) (d x) (hqx.differentiableAt (by simp))
      (differentiableAt_id.prodMk (differentiableAt_const s))
    have he : fderiv ℝ (fun y:E=>q (y,s)) (d x) v =
        fderiv ℝ q (e (x,s)) (v,0) := by
      have hi := (hasFDerivAt_prodMk_left (𝕜:=ℝ) (d x) s).fderiv
      have hh := congrArg (fun A:E→L[ℝ]ℝ=>A v) hc
      rw [ContinuousLinearMap.comp_apply,hi] at hh
      exact hh
    rwa [←he]
  have hvcd : ContDiffAt ℝ ∞ (fun y=>fderiv ℝ q y (v,0)) (e (x,s)) :=
    (hqx.fderiv_right (by simp)).clm_apply contDiffAt_const
  obtain ⟨A,hAsub,hA,hxA⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source hxe))
      (hvcd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hvfull)))
  let O := e.source ∩ e ⁻¹' A
  have hO : IsOpen O :=
    e.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_source hA
  obtain ⟨Z,hZ,hZcoord,hZrate⟩ := exists_unitSpeedVectorField_on_directional_chart
    e.symm hq (fun _ _=>rfl) (v,0)
  have hsub : O⊆e.symm '' {y | y∈e.target ∧ fderiv ℝ q y (v,0)≠0} := by
    intro y hy
    exact ⟨e y,hAsub hy.2,e.left_inv hy.1⟩
  have hZtime : ∀z∈O,(Z z).2=0 := by
    intro z hz
    have hc := congrArg Prod.snd (hZcoord z (hsub hz))
    have hd := mfderiv_comp z
      (differentiableAt_snd.mdifferentiableAt)
      (e.mdifferentiableAt (by simp) hz.1)
    have hvd := congrArg
      (fun A:TangentSpace (I.prod 𝓘(ℝ,ℝ)) z→L[ℝ]ℝ=>A (Z z)) hd
    have hf : (Prod.snd ∘ e : X×ℝ→ℝ)=Prod.snd := rfl
    rw [hf,mfderiv_snd,mfderiv_eq_fderiv,fderiv_snd] at hvd
    have hvd' : (Z z).2=(mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E×ℝ) e z (Z z)).2 := hvd
    apply hvd'.trans
    change (mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E×ℝ) e.symm.symm z (Z z)).2=0
    simpa only [Prod.smul_snd,smul_zero] using hc
  refine ⟨O,⟨hxe,hxA⟩,hO,fun z hz=>⟨hdint hz.1.1,mem_univ _⟩,
    Z,hZ.mono hsub,hZtime,?_⟩
  intro z hz
  have hr := hZrate z (hsub hz)
  have he : Z z=((Z z).1,0) := Prod.ext rfl (hZtime z hz)
  change (mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) F z (Z z) : ℝ)=-1 at hr
  rw [he] at hr
  exact (spatial_rate I F hF z (Z z).1).symm.trans hr
end Poincare4D.NativeComparisonTransport
