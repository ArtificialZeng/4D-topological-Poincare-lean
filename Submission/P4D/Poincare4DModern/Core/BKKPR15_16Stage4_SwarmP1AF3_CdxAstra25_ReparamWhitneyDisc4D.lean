import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusPunctureReparam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_69C_WhitneyKinkStage3Repack4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Interior changes of Whitney base coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

def cdxAstra25_paramWhitney (W : CInfFramedDisc b) (a : SwarmInteriorPunctureParam) :
    CInfFramedDisc b where
  framing := W.framing.comp ⟨a.handleEquiv,a.continuous_handleEquiv⟩
  agrees_boundary := fun p => by
    change W.framing (a.handleEquiv p.1) = b.map p
    rw [a.handleEquiv_fix_boundary p]; exact W.agrees_boundary p
  disjoint_K := W.disjoint_K.mono_left (by rintro _ ⟨p,rfl⟩; exact ⟨_,rfl⟩)
  locally_injective := fun p => by
    obtain ⟨U,hU,hUinj⟩ := W.locally_injective (a.handleEquiv p)
    exact ⟨a.handleEquiv ⁻¹' U, a.continuous_handleEquiv.continuousAt.preimage_mem_nhds hU,
      fun x hx y hy heq => a.handleEquiv.injective (hUinj hx hy heq)⟩
  extMap := W.extMap ∘ a.baseLift.toEquiv
  contMDiff_extMap := W.contMDiff_extMap.comp a.baseLift.contDiff_toFun.contMDiff
  extMap_eq := fun p => by
    change W.extMap (a.baseLift.toEquiv (handleToEuc4 p)) = W.framing (a.handleEquiv p)
    rw [a.baseLift_handle]; exact W.extMap_eq _

theorem cdxAstra25_paramWhitney_bij (W : CInfFramedDisc b) (a : SwarmInteriorPunctureParam)
    (hW : SwarmW04EDiscBij W) : SwarmW04EDiscBij (cdxAstra25_paramWhitney W a) := by
  intro p
  let z := handleToEuc4 p
  let w := handleToEuc4 (a.handleEquiv p)
  have hw : a.baseLift.toEquiv z = w := a.baseLift_handle p
  have hd : DifferentiableAt ℝ (chartAt Euc4 (W.extMap w) ∘ W.extMap) w := by
    have h := (contMDiffAt_iff.mp (W.contMDiff_extMap w)).2
    simpa [modelWithCornersSelf_coe, Function.comp_def] using
      (h.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
  change Function.Bijective (fderiv ℝ
    ((chartAt Euc4 (W.extMap (a.baseLift.toEquiv z)) ∘ W.extMap) ∘ a.baseLift.toEquiv) z)
  rw [hw, fderiv_comp z (by rwa [hw]) (a.baseLift.contDiff_toFun.differentiable (by simp) z), hw]
  exact (hW (a.handleEquiv p)).comp (a.baseLift.bijective_fderiv z)

theorem cdxAstra25_paramWhitney_coreMap (W : CInfFramedDisc b) (a : SwarmInteriorPunctureParam) :
    discCoreMap4D (cdxAstra25_paramWhitney W a) = discCoreMap4D W ∘ a.ψ.toEquiv := by
  funext x
  exact congrArg W.extMap (a.baseLift_apply x 0)

theorem cdxAstra25_paramWhitney_range (W : CInfFramedDisc b) (a : SwarmInteriorPunctureParam) :
    range (cdxAstra25_paramWhitney W a).core = range W.core := by
  change range (W.core ∘ a.discEquiv) = _
  exact a.discEquiv.surjective.range_comp W.core

theorem cdxAstra25_paramWhitney_transverse {f g : Euc2 → M} {x y : Euc2}
    (a : SwarmInteriorPunctureParam) (hf : ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ f)
    (ht : IsManifoldTransverseAt 4 f g (a.ψ.toEquiv x) y) :
    IsManifoldTransverseAt 4 (f ∘ a.ψ.toEquiv) g x y := by
  intro he
  let e := chartAt Euc4 (f (a.ψ.toEquiv x))
  have hd : DifferentiableAt ℝ (e ∘ f) (a.ψ.toEquiv x) :=
    (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_chart (I := 𝓘(ℝ,Euc4))
      (x := f (a.ψ.toEquiv x))).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))).comp _ hf.contMDiffAt)).differentiableAt (by simp)
  change LinearMap.range (fderiv ℝ ((e ∘ f) ∘ a.ψ.toEquiv) x).toLinearMap ⊔ _ = ⊤
  rw [fderiv_comp x hd (a.ψ.contDiff_toFun.differentiable (by simp) _)]
  change LinearMap.range ((fderiv ℝ (e ∘ f) _).toLinearMap.comp (fderiv ℝ a.ψ.toEquiv x).toLinearMap) ⊔ _ = ⊤
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (a.ψ.bijective_fderiv x).2)]
  exact ht he

variable [SecondCountableTopology M] {r : M → HalfLine} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v5 η P) (a : Qv.Q.S.κ → SwarmInteriorPunctureParam)

/-- The Stage-3 data with all Whitney disks pulled back on their bases. -/
def cdxAstra25_paramStage3 : Stage3CleanDualOutput P (stage4PieceRadius_A3 η) :=
  { Qv.Q.S with
    whitney := fun k => cdxAstra25_paramWhitney (Qv.Q.S.whitney k) (a k)
    whitney_small := fun k => (Qv.Q.S.whitney_small k).mono (by rintro _ ⟨p,rfl⟩; exact ⟨_,rfl⟩)
    whitney_lf := Qv.Q.S.whitney_lf.subset fun _ _ ⟨_,h⟩ => ⟨_,h⟩
    whitney_bij_fderiv := fun k => cdxAstra25_paramWhitney_bij _ _ (Qv.Q.S.whitney_bij_fderiv k)
    whitney_dp_open := by
      intro k u v hn he
      have ho := Qv.Q.S.whitney_dp_open k ((a k).discEquiv u) ((a k).discEquiv v)
        (fun h => hn ((a k).discEquiv.injective h)) he
      constructor
      · rw [← (a k).ψ.toEquiv.symm_apply_apply u.1]
        exact (a k).mapsTo_inv_open ho.1
      · rw [← (a k).ψ.toEquiv.symm_apply_apply v.1]
        exact (a k).mapsTo_inv_open ho.2
    whitney_finite_dp := by
      intro k
      let T := Equiv.prodCongr (a k).discEquiv (a k).discEquiv
      exact ((Qv.Q.S.whitney_finite_dp k).preimage T.injective.injOn).subset
        (fun p hp => ⟨(fun h => hp.1 ((a k).discEquiv.injective h)),hp.2⟩) }

#print axioms cdxAstra25_paramWhitney_bij
#print axioms cdxAstra25_paramWhitney_transverse
#print axioms cdxAstra25_paramStage3
end Poincare4DModern.Core
