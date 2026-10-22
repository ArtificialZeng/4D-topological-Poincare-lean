import FixedSheetTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetTransverseStep
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition
open DifferentialGeometry.Topology

/-- A true Sard choice for ONE perturbed disk and the unchanged sphere sheet. -/
theorem fixedSheetPatchTarget_holds : fixedSheetPatchTarget := by
  intro X _ _ _ _ e a d g hd hg ρ hρ hcompact hsupp hbound V hV hpairs hone ε hε
  have hcompact' : IsCompact ((univ : Set ℂ)∩tsupport ρ) := by
    simpa only [univ_inter] using hcompact.isCompact
  have hsupp' : (univ : Set ℂ)∩tsupport ρ ⊆ d ⁻¹' e.source :=
    fun _ h=>hsupp h.2
  obtain ⟨η,hη,hjoint,htarget,hfixed,_,hsmall⟩ :=
    e.exists_pos_contMDiffOn_patchMap_bump hd.contMDiffOn hρ.contMDiffOn
      hcompact' hsupp' hbound
  let D : MixedSpace → Ambient := fun q=>e (d q.1)-e (g q.2)
  have hl : ContMDiffOn MixedModel JFour ∞ (fun q : MixedSpace=>d q.1) V :=
    (hd.comp contMDiff_fst).contMDiffOn
  have hr : ContMDiffOn MixedModel JFour ∞ (fun q : MixedSpace=>g q.2) V :=
    (hg.comp contMDiff_snd).contMDiffOn
  have hD : ContMDiffOn MixedModel ICoord ∞ D V :=
    (e.contMDiffOn.comp hl (fun q hq=>(hpairs q hq).1)).sub
      (e.contMDiffOn.comp hr (fun q hq=>(hpairs q hq).2))
  obtain ⟨v,hv,hreg⟩ :=
    DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph
      a hD hV (lt_min hε hη)
  have hvε : ‖v‖<ε := hv.trans_le (min_le_left _ _)
  have hvη : ‖v‖<η := hv.trans_le (min_le_right _ _)
  let β : ℂ → X := e.patchMap d (fun z=>e (d z)-ρ z • v)
  have hβ : ContMDiff IPlane JFour ∞ β := by
    apply contMDiffOn_univ.mp
    exact hjoint.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun z hz=>⟨by simpa only [mem_ball,dist_zero_right] using hvη,hz⟩)
  have hcoords (z : ℂ) (hz : d z∈e.source) :
      β z∈e.source ∧ e (β z)=e (d z)-ρ z • v :=
    ⟨e.patchMap_mem_source d _ hz (htarget v hvη z (mem_univ _) hz),
      e.apply_patchMap d _ hz (htarget v hvη z (mem_univ _) hz)⟩
  refine ⟨v,β,hvε,rfl,hβ,hfixed v,?_,?_⟩
  · intro z hz
    refine ⟨(hcoords z hz).1,(hcoords z hz).2,?_⟩
    rw [(hcoords z hz).2]
    exact (hsmall v z).trans_lt hvε
  · intro q hq hcollision
    have hbl : MDifferentiableAt MixedModel JFour (β ∘ Prod.fst) q :=
      ((hβ.comp contMDiff_fst).contMDiffAt).mdifferentiableAt (by simp)
    have hgr : MDifferentiableAt MixedModel JFour (g ∘ Prod.snd) q :=
      ((hg.comp contMDiff_snd).contMDiffAt).mdifferentiableAt (by simp)
    apply (DifferentialGeometry.Manifold.surjective_mfderiv_coincidence_iff_in_chart
      e (by simp) hbl hgr hcollision (hcoords q.1 (hpairs q hq.1).1).1).mp
    have heq : (fun z : MixedSpace=>e (β z.1)-e (g z.2)) =ᶠ[𝓝 q]
        (fun z=>D z-v) := by
      filter_upwards [hV.mem_nhds hq.1] with z hz
      rw [(hcoords z.1 (hpairs z hz).1).2,hone z hz,one_smul]
      dsimp only [D]
      abel
    have hderiv : mfderiv MixedModel ICoord (fun z=>D z-v) q =
        mfderiv MixedModel ICoord D q := by
      change mfderiv MixedModel ICoord (D - fun _=>v) q = _
      rw [mfderiv_sub ((hD.contMDiffAt (hV.mem_nhds hq.1)).mdifferentiableAt (by simp))
        mdifferentiableAt_const,mfderiv_const]
      exact sub_zero _
    dsimp only [Function.comp_apply]
    rw [heq.mfderiv_eq,hderiv]
    apply hreg q hq
    have hzero : e (β q.1)-e (g q.2)=0 := by rw [hcollision,sub_self]
    rw [heq.eq_of_nhds] at hzero
    exact sub_eq_zero.mp hzero

#print axioms fixedSheetPatchTarget_holds
end Poincare4D.ActualFixedSheetTransverseStep
