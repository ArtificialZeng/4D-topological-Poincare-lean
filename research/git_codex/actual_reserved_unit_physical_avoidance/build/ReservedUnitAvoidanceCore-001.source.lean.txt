import ReservedUnitAvoidanceTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical
namespace Poincare4D.ActualReservedUnitPhysicalAvoidance
open ActualSameGMixedHitContinuation

/-- Physical avoidance is proved by two real geometric cases. When the unit
met the old cap, its source is in the cut by the old STRICT foot bound and
all-parameter mixed-image injectivity excludes every nonzero parameter.
Otherwise compact continuity preserves genuine zero-image avoidance. -/
theorem reservedUnitPhysicalAvoidanceTarget_holds : reservedUnitPhysicalAvoidanceTarget := by
  intro X _ _ family g r R rho _hr _hrR hrho hfamily hzero I e hphysical y0 hy0
  by_cases h0 : g y0∈family 0 '' closedBall (0:ℂ) 1
  · obtain ⟨z0,hz0,he0⟩ := h0
    have hy0r : y0∈closedBall (0:ℂ) r := by
      simpa only [mem_closedBall,dist_zero_right] using (hzero z0 hz0 y0 hy0 he0).le
    let v0 : ball (0:ℂ) rho := ⟨0,mem_ball_self hrho⟩
    let p0 : {p : ℂ × ℂ // p.1∈closedBall (0:ℂ) 1 ∧
        p.2∈closedBall (0:ℂ) r ∧ family v0.val p.1=g p.2} :=
      ⟨(z0,y0),hz0,hy0r,he0⟩
    let i0 : I := (e v0).symm p0
    have hi0 : family v0.val (e v0 i0).val.1=g y0 := by
      change family v0.val (e v0 ((e v0).symm p0)).val.1=g y0
      rw [(e v0).apply_symm_apply]
      exact he0
    have hhalf : 0<rho/2 := half_pos hrho
    have hhalfR : rho/2<rho := half_lt_self hrho
    refine ⟨rho/2,hhalf,hhalfR,?_⟩
    intro v hv hv0 z hz he
    let vv : ball (0:ℂ) rho := ⟨v,ball_subset_ball hhalfR.le hv⟩
    let pv : {p : ℂ × ℂ // p.1∈closedBall (0:ℂ) 1 ∧
        p.2∈closedBall (0:ℂ) r ∧ family vv.val p.1=g p.2} :=
      ⟨(z,y0),hz,hy0r,he⟩
    let i : I := (e vv).symm pv
    have hi : family vv.val (e vv i).val.1=g y0 := by
      change family vv.val (e vv ((e vv).symm pv)).val.1=g y0
      rw [(e vv).apply_symm_apply]
      exact he
    have hvv : vv=v0 := hphysical vv v0 i i0 (hi.trans hi0.symm)
    exact hv0 (congrArg Subtype.val hvv)
  · have hU : IsOpen ({g y0}ᶜ : Set X) := isClosed_singleton.isOpen_compl
    have hbase : family 0 '' closedBall (0:ℂ) 1⊆({g y0}ᶜ : Set X) := by
      intro x hx hmem
      have he : x=g y0 := mem_singleton_iff.mp hmem
      exact h0 (he ▸ hx)
    obtain ⟨eta,heta,hetarho,hcontrol⟩ := uniform_compact_family_image
      family rho hrho hfamily (closedBall (0:ℂ) 1) (isCompact_closedBall _ _)
      ({g y0}ᶜ : Set X) hU hbase
    refine ⟨eta,heta,hetarho,?_⟩
    intro v hv _hv0 z hz he
    exact (hcontrol v hv (mem_image_of_mem (family v) hz)) (mem_singleton_iff.mpr he)

end Poincare4D.ActualReservedUnitPhysicalAvoidance
#print axioms Poincare4D.ActualReservedUnitPhysicalAvoidance.reservedUnitPhysicalAvoidanceTarget_holds
