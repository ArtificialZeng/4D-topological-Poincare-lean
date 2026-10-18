import RegularSlabFields
import DifferentialGeometry.Topology.Morse.RegularLevel.DirectionalField

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.RegularSlabFields
open DifferentialGeometry.Topology.Morse

/-- A normalized local field supported away from the native boundary is
available at every regular interior point. No boundaryless atlas on X is used. -/
theorem exists_interior_local_field
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
    (g : X→ℝ) (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (x:X) (hx:I.IsInteriorPoint x) (hreg:¬IsCriticalPointAt I g x) :
    ∃ O : Set X,x∈O ∧ IsOpen O ∧ O⊆I.interior X ∧
      ∃ V : (y:X)→TangentSpace I y,
        ContMDiffOn I I.tangent ∞ (fun y=>(⟨y,V y⟩ : TangentBundle I X)) O ∧
        ∀y∈O,NormedSpace.fromTangentSpace (g y) (mfderiv I 𝓘(ℝ,ℝ) g y (V y))=-1 := by
  obtain ⟨d,hxd,hdint,_hd,_hdi⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hx
  let q : E→ℝ := g ∘ d.symm
  have hq : ContDiffOn ℝ ∞ q d.target :=
    contMDiffOn_iff_contDiffOn.mp
      ((hg.contMDiffOn (s:=Set.univ)).comp d.symm.contMDiffOn (fun _ _=>mem_univ _))
  have hqx : ContDiffAt ℝ ∞ q (d x) := hq.contDiffAt (d.open_target.mem_nhds (d.map_source hxd))
  have hqn : fderiv ℝ q (d x)≠0 := by
    intro hz
    apply hreg
    have heq : g =ᶠ[𝓝 x] q ∘ d := by
      filter_upwards [d.open_source.mem_nhds hxd] with y hy
      exact congrArg g (d.left_inv hy).symm
    have he : (mfderiv I 𝓘(ℝ,ℝ) g x : E→L[ℝ] ℝ)=mfderiv I 𝓘(ℝ,ℝ) (q ∘ d) x := heq.mfderiv_eq
    have hc : (mfderiv I 𝓘(ℝ,ℝ) (q ∘ d) x : E→L[ℝ] ℝ)=
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) q (d x) : E→L[ℝ] ℝ).comp (mfderiv I 𝓘(ℝ,E) d x) :=
      mfderiv_comp x ((hqx.differentiableAt (by simp)).mdifferentiableAt)
        (d.mdifferentiableAt (by simp) hxd)
    have hqm : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) q (d x) : E→L[ℝ] ℝ)=0 :=
      (mfderiv_eq_fderiv).trans hz
    have hh : (mfderiv I 𝓘(ℝ,ℝ) g x : E→L[ℝ] ℝ)=0 := by
      rw [he,hc,hqm,ContinuousLinearMap.zero_comp]
      rfl
    exact hh
  obtain ⟨v,hv⟩ : ∃v:E,fderiv ℝ q (d x) v≠0 := by
    by_contra! h
    apply hqn
    ext v
    exact h v
  have hvcd : ContDiffAt ℝ ∞ (fun y=>fderiv ℝ q y v) (d x) :=
    (hqx.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hvcont : ContinuousAt (fun y=>fderiv ℝ q y v) (d x) := hvcd.continuousAt
  obtain ⟨A,hAsub,hA,hxA⟩ := mem_nhds_iff.mp
    (inter_mem (d.open_target.mem_nhds (d.map_source hxd))
      (hvcont.preimage_mem_nhds (isOpen_ne.mem_nhds hv)))
  let O := d.source ∩ d ⁻¹' A
  have hO : IsOpen O := d.contMDiffOn.continuousOn.isOpen_inter_preimage d.open_source hA
  obtain ⟨V,hVsmooth,_hVcoord,hVrate⟩ := exists_unitSpeedVectorField_on_directional_chart
    d.symm hq (fun _ _=>rfl) v
  have hsub : O ⊆ d.symm '' {y | y∈d.target ∧ fderiv ℝ q y v≠0} := by
    intro y hy
    exact ⟨d y,hAsub hy.2,d.left_inv hy.1⟩
  exact ⟨O,⟨hxd,hxA⟩,hO,fun _ hy=>hdint hy.1,V,hVsmooth.mono hsub,
    fun _ hy=>hVrate _ (hsub hy)⟩
end Poincare4D.RegularSlabFields
