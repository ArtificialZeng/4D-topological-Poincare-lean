import ActualTriplePatchFamily
import TripleDifferenceSard

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalTripleExclusion
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition
open FiniteNativePatchFamily

/-- Genuine local triple exclusion: only two original source points need
be movable. The whole fixed open triple region is free of triple coincidences. -/
theorem localTripleExclusionTarget_holds : localTripleExclusionTarget := by
  intro X _ _ _ _ d hd U hU x y z hx hy hxy hxz hyz hexy hexz hint
  let e := nativeInteriorChart (d x)
  obtain ⟨ρ,η,W,B⟩ := exists_two_actual_triple_bumps d hd U hU x y z hx hy hxy hxz hyz hexy hexz hint
  obtain ⟨δ,hδ,hjoint,hcoords⟩ := exists_actual_two_parameter_patch e d hd ρ η
    B.smooth_left B.smooth_right B.compact_left B.compact_right B.bounds
    (fun t ht=>(B.support_left ht).2) (fun t ht=>(B.support_right ht).2)
  refine ⟨ρ,η,W,δ,B.smooth_left,B.smooth_right,B.compact_left,B.compact_right,B.bounds,
    B.disjoint,B.support_left,B.support_right,B.open_region,B.centre,B.local_data,hδ,hjoint,?_⟩
  intro ε hε
  obtain ⟨p,hp,hno⟩ := exists_small_avoiding_triple_difference e d hd W B.open_region
    (fun q hq=>by
      rcases B.local_data q hq with ⟨_,_,_,_,_,_,ha,hb,hc⟩
      exact ⟨ha,hb,hc⟩) (min ε δ) (lt_min hε hδ)
  have hpδ : ‖p‖<δ := hp.trans_le (min_le_right _ _)
  have hs : ContDiff ℝ ∞ (fun t : ℂ=>(p,t)) := contDiff_const.prodMk contDiff_id
  have hβ : ContMDiff IPlane JFour ∞ (triplePatch e d ρ η p) := by
    apply contMDiffOn_univ.mp
    exact hjoint.comp hs.contMDiff.contMDiffOn
      (fun t _=>⟨by simpa only [mem_ball,dist_zero_right] using hpδ,mem_univ t⟩)
  refine ⟨p,hp,hβ,triple_patch_relative_replacement e d ρ η B.compact_left B.compact_right U
    (fun t ht=>(B.support_left ht).1) (fun t ht=>(B.support_right ht).1) δ hjoint p hpδ,?_⟩
  intro q hq he
  rcases he with ⟨hab,hac⟩
  rcases B.local_data q hq with ⟨hρa,hηa,hρb,hηb,hρc,hηc,ha,hb,hc⟩
  have hca : e (triplePatch e d ρ η p q.1)=e (d q.1)-p 0 := by
    simpa only [hρa,hηa,one_smul,zero_smul,sub_zero] using (hcoords p hpδ q.1 ha).2
  have hcb : e (triplePatch e d ρ η p q.2.1)=e (d q.2.1)-p 1 := by
    simpa only [hρb,hηb,one_smul,zero_smul,sub_zero] using (hcoords p hpδ q.2.1 hb).2
  have hcc : e (triplePatch e d ρ η p q.2.2)=e (d q.2.2) := by
    simpa only [hρc,hηc,zero_smul,sub_zero] using (hcoords p hpδ q.2.2 hc).2
  have hA : e (d q.1)-p 0=e (d q.2.2) := hca.symm.trans ((congrArg e hac).trans hcc)
  have hB : e (d q.2.1)-p 1=e (d q.2.2) :=
    hcb.symm.trans ((congrArg e (hab.symm.trans hac)).trans hcc)
  apply hno q hq
  funext i
  fin_cases i
  · change e (d q.1)-e (d q.2.2)=p 0
    rw [←hA]
    abel
  · change e (d q.2.1)-e (d q.2.2)=p 1
    rw [←hB]
    abel
end Poincare4D.ActualLocalTripleExclusion
