import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_70_NativeTurnChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Retain the native base support and normal-preserving transport
that are needed to separate a subsequent seam bridge from the base turn. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}


/-- The native chart contains the full retained product, including its seam.
The inverse straightening preserves that product because it is the identity
off the strict base and never changes the normal coordinate. -/
theorem cdx25B_native_chart_of_sphere
    {Z : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z k) :
    let F := (S1.B.base k).F (S1.ρ k)
    ∃ U : Set Euc4, IsOpen U ∧
      euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g,
        (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
        Metric.closedBall (0 : Euc 2) (1+2*Sph.ε_punc)) ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ p ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p)) ∧
      InjOn F U := by
  intro F
  let H := Sph.Φ_str.symm
  let D := cdx25B_strictBase S1 k
  have hs : ∀ p : Euc4, euc4SndCLM (H.toEquiv p) = euc4SndCLM p :=
    cdx25B_normal_preserving_symm Sph.Φ_str Sph.hΦ_snd
  have hfix₀ (u v : Euc 2) (hu : u ∉ D) :
      Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) :=
    Sph.hΦ_fix_out u v (fun h => hu (Sph.hBox_ret u (Metric.ball_subset_closedBall h)))
  have hf : ∀ u v : Euc 2, u ∉ D → H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) :=
    cdx25B_fixed_compl_symm Sph.Φ_str D hfix₀
  obtain ⟨V,hV,hSub,hcd,hbij,hinj⟩ := Sph.hFstr_open_dom
  let Fstr := F ∘ Sph.Φ_str.toEquiv
  let U := H.toEquiv ⁻¹' V
  have hU : IsOpen U := hV.preimage H.contDiff_toFun.continuous
  have heq : F = Fstr ∘ H.toEquiv := by
    funext p
    change F p = F (Sph.Φ_str.toEquiv (Sph.Φ_str.toEquiv.symm p))
    rw [Equiv.apply_symm_apply]
  refine ⟨U,hU,?_,?_,?_,?_⟩
  · rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    apply hSub
    by_cases h : u ∈ D
    · have h' := cdx25B_fixed_compl_preserves H D hs hf u v h
      exact ⟨(euc4FstCLM (H.toEquiv (euc2ProdToEuc4 (u,v))),v),
        ⟨⟨h'.1.le,fun j => (h'.2 j).le⟩,hv⟩,
        (cdx25B_normal_preserving_apply H hs u v).symm⟩
    · rw [hf u v h]
      exact ⟨(u,v),⟨hu,hv⟩,rfl⟩
  · rw [heq]
    exact hcd.comp H.contDiff_toFun.contMDiff.contMDiffOn (fun _ hp => hp)
  · intro p hp
    rw [heq]
    let c := chartAt Euc4 (Fstr (H.toEquiv p))
    have hDc : DifferentiableAt ℝ (c ∘ Fstr) (H.toEquiv p) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hcd.contMDiffAt (hV.mem_nhds hp)))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((c ∘ Fstr) ∘ H.toEquiv) p)
    rw [fderiv_comp _ hDc (H.contDiff_toFun.differentiable (by simp) _)]
    exact (hbij _ hp).comp (H.bijective_fderiv p)
  · rw [heq]
    intro p hp q hq he
    exact H.toEquiv.injective (hinj hp hq he)

end
#print axioms cdx25B_native_chart_of_sphere
end Poincare4DModern.Core
