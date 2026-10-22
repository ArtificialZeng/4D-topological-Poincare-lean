import MixedTripleSard
import MixedTripleCompact

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleExclusion
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition
open ActualLocalTripleExclusion FiniteNativePatchFamily

/-- The frozen local target, with the same sphere g throughout. Arbitrary
open parameter gates may retain rank, chart buffers and other old properties. -/
theorem fixedMixedTriplePatchTarget_holds : fixedMixedTriplePatchTarget := by
  intro X _ _ _ _ e a d g hd hg ρ η hρ hη hρc hηc hbounds _hdisjoint
    hρs hηs U hρU hηU W hW hchart hplateau L hL hold G hG h0G ε hε
  obtain ⟨δ,hδ,hjoint,hcoords⟩ := exists_actual_two_parameter_patch
    e d hd ρ η hρ hη hρc hηc hbounds hρs hηs
  obtain ⟨P,hP,h0P,hPold⟩ := exists_old_no_mixed_triples_parameter_neighborhood
    e d g hg.continuous ρ η L hL hold δ hδ hjoint
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (((hG.inter hP).inter isOpen_ball).mem_nhds
      (show (0:TripleParameters)∈(G∩P)∩ball 0 δ from ⟨⟨h0G,h0P⟩,mem_ball_self hδ⟩))
  obtain ⟨p,hp,hno⟩ := exists_small_avoiding_mixed_triple_difference
    e a d g hd hg W hW hchart (min ε r) (lt_min hε hr)
  have hpGood : p∈(G∩P)∩ball 0 δ :=
    hball (by simpa only [mem_ball,dist_zero_right] using hp.trans_le (min_le_right _ _))
  have hpδ : ‖p‖<δ := by simpa only [mem_ball,dist_zero_right] using hpGood.2
  have hs : ContDiff ℝ ∞ (fun t : ℂ=>(p,t)) := contDiff_const.prodMk contDiff_id
  have hβ : ContMDiff IPlane JFour ∞ (triplePatch e d ρ η p) := by
    apply contMDiffOn_univ.mp
    exact hjoint.comp hs.contMDiff.contMDiffOn
      (fun t _=>⟨by simpa only [mem_ball,dist_zero_right] using hpδ,mem_univ t⟩)
  refine ⟨p,triplePatch e d ρ η p,hp.trans_le (min_le_left _ _),hpGood.1.1,rfl,hβ,
    triple_patch_relative_replacement e d ρ η hρc hηc U hρU hηU δ hjoint p hpδ,?_⟩
  intro q hq he
  rcases hq with hq | hq
  · exact hPold p hpGood.1.2 q hq he
  · rcases he with ⟨hab,hac⟩
    rcases hplateau q hq.1 with ⟨hρa,hηa,hρb,hηb⟩
    rcases hchart q hq.1 with ⟨ha,hb,_hc⟩
    have hca : e (triplePatch e d ρ η p q.1)=e (d q.1)-p 0 := by
      simpa only [hρa,hηa,one_smul,zero_smul,sub_zero] using (hcoords p hpδ q.1 ha).2
    have hcb : e (triplePatch e d ρ η p q.2.1)=e (d q.2.1)-p 1 := by
      simpa only [hρb,hηb,one_smul,zero_smul,sub_zero] using (hcoords p hpδ q.2.1 hb).2
    have hA : e (d q.1)-p 0=e (g q.2.2) := hca.symm.trans (congrArg e hac)
    have hB : e (d q.2.1)-p 1=e (g q.2.2) :=
      hcb.symm.trans (congrArg e (hab.symm.trans hac))
    apply hno q hq
    funext i
    fin_cases i
    · change e (d q.1)-e (g q.2.2)=p 0
      rw [←hA]
      abel
    · change e (d q.2.1)-e (g q.2.2)=p 1
      rw [←hB]
      abel

#print axioms fixedMixedTriplePatchTarget_holds
end Poincare4D.ActualMixedTripleExclusion
