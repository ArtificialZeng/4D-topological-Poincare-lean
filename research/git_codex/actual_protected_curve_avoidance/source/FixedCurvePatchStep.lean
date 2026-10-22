import CurveDifferenceSard
import CurveCompactPreservation
import CurvePatchRelative

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualProtectedCurveAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition

/-- Genuine fixed single-bump curve avoidance, retaining the OLD compact
curve-free set while remaining in an arbitrary OPEN parameter gate. -/
theorem fixedCurvePatchStepTarget_holds : fixedCurvePatchStepTarget := by
  intro X _ _ _ _ e d hd c hc ρ hρ hcompact hbound hsource U hU W hW hchart hplateau
    L hL hold G hG h0G ε hε
  have hcompact' : IsCompact ((univ : Set ℂ)∩tsupport ρ) := by
    simpa only [univ_inter] using hcompact.isCompact
  have hsource' : (univ : Set ℂ)∩tsupport ρ⊆d ⁻¹' e.source := fun _ h=>hsource h.2
  obtain ⟨δ,hδ,hjoint,htarget,hfixed,hzero,_hboundshift⟩ :=
    e.exists_pos_contMDiffOn_patchMap_bump hd.contMDiffOn hρ.contMDiff.contMDiffOn
      hcompact' hsource' hbound
  let F := curvePatch e d ρ
  have hFjoint : ContMDiffOn (ICoord.prod IPlane) JFour ∞ (uncurry F)
      (ball 0 δ ×ˢ univ) := hjoint
  have hF0 : F 0=d := funext hzero
  have hFAt (z : ℂ) : ContMDiffAt (ICoord.prod IPlane) JFour ∞ (uncurry F) (0,z) :=
    hFjoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨by simpa only [mem_ball,dist_self] using hδ,mem_univ _⟩)
  have hold' : CurveFreeOn (F 0) c L := by rw [hF0]; exact hold
  obtain ⟨V,hVo,h0V,hV⟩ := exists_open_curve_free_parameter_tube F c hc.continuous L hL
    (fun q _=>⟨(hFAt (c q.1)).continuousAt,(hFAt q.2).continuousAt⟩) hold'
  have hgood : ∀ᶠ v : Ambient in 𝓝 0,v∈G ∧ v∈V ∧ ‖v‖<δ := by
    filter_upwards [hG.mem_nhds h0G,hVo.mem_nhds h0V,
      isOpen_ball.mem_nhds (show (0:Ambient)∈ball 0 δ from by
        simpa only [mem_ball,dist_self] using hδ)] with v hvG hvV hvδ
    exact ⟨hvG,hvV,by simpa only [mem_ball,dist_zero_right] using hvδ⟩
  obtain ⟨η,hη,hηgood⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨p,hp,hno⟩ := exists_small_avoiding_curve_difference e d hd c hc W hW hchart
    (min ε η) (lt_min hε hη)
  let v : Ambient := -p
  have hvε : ‖v‖<ε := by simpa only [v,norm_neg] using hp.trans_le (min_le_left _ _)
  have hvη : ‖v‖<η := by simpa only [v,norm_neg] using hp.trans_le (min_le_right _ _)
  have hvgood := hηgood (by simpa only [dist_zero_right] using hvη)
  have hvδ : ‖v‖<δ := hvgood.2.2
  let β := F v
  have hβ : ContMDiff IPlane JFour ∞ β := by
    intro z
    have h : ContMDiffAt (ICoord.prod IPlane) JFour ∞ (uncurry F) (v,z) :=
      hFjoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨by simpa only [mem_ball,dist_zero_right] using hvδ,mem_univ _⟩)
    exact h.comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨v,β,hvε,hvgood.1,rfl,hβ,
    curve_patch_relative_replacement e d ρ hcompact U hU δ hFjoint v hvδ,
    hfixed v,?_⟩
  intro q hq
  rcases hq with hq|hq
  · exact hV v hvgood.2.1 q hq
  · intro heq
    have hρcurve : ρ (c q.1)=0 := (hplateau q hq).1
    have hρdisk : ρ q.2=1 := (hplateau q hq).2
    have hcf : β (c q.1)=d (c q.1) := curve_patch_fixed_of_zero e d ρ v _ hρcurve
    have hcoord : e (β q.2)=e (d q.2)-v := by
      have h := e.apply_patchMap d (fun z=>e (d z)-ρ z • v)
        (hchart q hq).2 (htarget v hvδ q.2 (mem_univ _) (hchart q hq).2)
      change e (e.patchMap d (fun z=>e (d z)-ρ z • v) q.2)=e (d q.2)-v
      simpa only [hρdisk,one_smul] using h
    have hA : e (d (c q.1))=e (d q.2)-v :=
      (congrArg e (hcf.symm.trans heq)).trans hcoord
    apply hno q hq
    change e (d (c q.1))-e (d q.2)=p
    rw [hA]
    dsimp only [v]
    abel

#print axioms fixedCurvePatchStepTarget_holds
end Poincare4D.ActualProtectedCurveAvoidance
