import InteriorExitTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualInteriorPositionTransport
open ManifoldArcRealization.FiniteFamilyDiskClearing
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' M M' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace H M] [ChartedSpace H' M']
  {J : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ E' H'}
  {HN N : Type*} [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
  {I : ModelWithCorners ℝ ℂ HN}

/-- The actual original sphere is injective, so its normal multiple-point
exceptional set is empty also after lifting. Every other Position field is
transported, rather than supplied as a successful lifted input. -/
theorem injectivePositionTransportTarget_holds
    (e : M' → M) (f : C(N,M)) (f' : C(N,M'))
    (δ : ℂ → M) (δ' : ℂ → M') (F : Set ℂ) (q : ℂ) :
    injectivePositionTransportTarget (I:=I) (J:=J) (K:=K) e f f' δ δ' F q := by
  intro hinj he hf hef hfinj hgerms hδs hq hqE hpos
  have hfun : e ∘ f' = f := funext hef
  have hvalues (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) : e (δ' z)=δ z :=
    (hgerms z hz).self_of_nhds
  have hhit : interiorHits f' δ' = interiorHits f δ := by
    ext z
    constructor
    · rintro ⟨hz, x, hx⟩
      refine ⟨hz, x, ?_⟩
      exact (hef x).symm.trans ((congrArg e hx).trans
        (hvalues z (mem_closedBall_zero_iff.mpr (le_of_lt hz))))
    · rintro ⟨hz, x, hx⟩
      refine ⟨hz, x, hinj ?_⟩
      exact (hef x).trans (hx.trans
        (hvalues z (mem_closedBall_zero_iff.mpr (le_of_lt hz))).symm)
  refine { smooth := hf
           immersion := ?_
           proper := ?_
           normal := ?_
           finite_hits := hhit.symm ▸ hpos.finite_hits
           interior := ?_
           exit := ?_ }
  · intro x
    apply (IsDiffImmersionAt.comp_isLocalDiffeomorphAt_right_iff
      f'.continuous.continuousAt (he (f' x)) (by simp)).mpr
    simpa only [hfun] using hpos.immersion x
  · apply isProperMap_of_comp_of_inj f'.continuous he.contMDiff.continuous _ hinj
    simpa only [hfun] using hpos.proper
  · refine ⟨∅, finite_empty, ?_, ?_⟩
    · intro x _ y hy
      apply hfinj
      exact (hef y).symm.trans ((congrArg e hy).trans (hef x))
    · intro x hx
      exact False.elim hx
  · intro z hz
    have hzo : z ∈ interiorHits f δ := hhit ▸ hz
    obtain ⟨hzE, ⟨d⟩⟩ := hpos.interior z hzo
    have hzb : z ∈ closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.mpr (le_of_lt hzo.1)
    obtain ⟨d', _⟩ := startDataTransportTarget_holds e f f' δ δ' z
      hinj he hf hef (hgerms z hzb) (hδs z hzb hzE) d
    exact ⟨hzE, ⟨d'⟩⟩
  · obtain ⟨d⟩ := hpos.exit
    have hqb : q ∈ closedBall (0:ℂ) 1 := sphere_subset_closedBall hq
    obtain ⟨d', _⟩ := exitDataTransportTarget_holds e f f' δ δ' q
      hinj he hf hef (hgerms q hqb) (hδs q hqb hqE) d
    exact ⟨d'⟩

end Poincare4D.ActualInteriorPositionTransport
#print axioms Poincare4D.ActualInteriorPositionTransport.injectivePositionTransportTarget_holds
