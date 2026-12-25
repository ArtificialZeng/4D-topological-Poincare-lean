import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_20_RelativeFramePatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Extract the actual raw-sphere chart on the neck disk; no global
injectivity of the immersed sphere is needed. The target chart has
the exact swapped horizontal-normal / vertical-base convention. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- The injective neck core of a regular immersed sphere has a genuine
injective open framed chart covering every point of a compact subdisk. -/
theorem cdx25B2_actual_neck_chart
    {K : Set M} (G : CInfFramedSphere M K)
    (hG : ∀ (q : SphereS2) (w : ClosedD2), Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (q,w)) ∘ sphereLocalFramedMap4D G q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q,w.1))))
    {γ : Euc 2 → Euc 3} {R R' : ℝ} (hRR' : R < R')
    (hγcd : ContDiffOn ℝ ∞ γ (Metric.ball (0 : Euc 2) R'))
    (hγS : ∀ u, ‖u‖ < R' → ‖γ u‖ = 1)
    (hγimm : ∀ u, ‖u‖ < R' → Injective (fderiv ℝ γ u))
    (hInj : InjOn (fun u : Euc 2 => G.extMap (γ u,0)) (Metric.closedBall 0 R)) :
    let L : Euc4 → M := fun z => G.extMap (γ (euc4FstCLM z),euc4SndCLM z)
    ∃ U : Set Euc4, IsOpen U ∧
      euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) R ×ˢ ({0} : Set (Euc 2))) ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L U ∧
      (∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z)) ∧
      InjOn L U ∧ (∀ z ∈ U, ‖euc4FstCLM z‖ < R' ∧ ‖euc4SndCLM z‖ < 1) := by
  intro L
  let V : Set Euc4 := {z | ‖euc4FstCLM z‖ < R' ∧ ‖euc4SndCLM z‖ < 1}
  have hV : IsOpen V := (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hLcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L V :=
    G.contMDiff_extMap.comp_contMDiffOn
      (((hγcd.comp euc4FstCLM.contDiff.contDiffOn
        (by exact fun _ hz => mem_ball_zero_iff.mpr hz.1)).prodMk
        euc4SndCLM.contDiff.contDiffOn).contMDiffOn)
  have hLb (z : Euc4) (hz : z ∈ V) :
      Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z) := by
    let u := euc4FstCLM z
    let w : ClosedD2 := ⟨euc4SndCLM z,mem_closedBall_zero_iff.mpr hz.2.le⟩
    have hu : ‖u‖ < R' := hz.1
    have huB := Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)
    have h := cdx25B2_lift_sphere_param_regular G hG w (hγcd.contDiffAt huB)
      (by filter_upwards [huB] with p hp using hγS p (mem_ball_zero_iff.mp hp))
      (hγimm u hu)
    have he : euc2ProdToEuc4 (u,w.1) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    simpa only [L,he] using h
  let T := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) R ×ˢ ({0} : Set (Euc 2)))
  have hT : IsCompact T := ((isCompact_closedBall _ _).prod isCompact_singleton).image
    euc2ProdToEuc4CLM.continuous
  have hTV : T ⊆ V := by
    rintro _ ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩
    have hw0 : w = 0 := hw
    subst w
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1‖ < R' ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).2‖ < 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_zero]
    exact ⟨(mem_closedBall_zero_iff.mp hu).trans_lt hRR',zero_lt_one⟩
  have hTi : InjOn L T := by
    rintro _ ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩ _ ⟨⟨v,w'⟩,⟨hv,hw'⟩,rfl⟩ he
    have hw0 : w = 0 := hw
    have hw0' : w' = 0 := hw'
    subst w; subst w'
    change G.extMap (γ (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).2) =
      G.extMap (γ (euc4ToEuc2Prod (euc2ProdToEuc4 (v,0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (v,0))).2) at he
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] at he
    have huv : u = v := hInj hu hv he
    rw [huv]
  obtain ⟨δ,hδ,hδsub,hδinj⟩ := r2b_injOn_open_nhds_of_compact hV hT hTV hLcd hLb hTi
  exact ⟨Metric.thickening δ T,Metric.isOpen_thickening,Metric.self_subset_thickening hδ T,
    hLcd.mono hδsub,fun z hz => hLb z (hδsub hz),hδinj,fun z hz => hδsub hz⟩

/-- Put the straightened retained-base chart in the coordinate order
(vertical puncture base, horizontal normal displacement). -/
def cdx25B2_swapArrival (x : Euc 2) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (x+euc4SndCLM z,euc4FstCLM z)

theorem cdx25B2_swapArrival_regular (x : Euc 2) :
    ContDiff ℝ ∞ (cdx25B2_swapArrival x) ∧
      ∀ z, Bijective (fderiv ℝ (cdx25B2_swapArrival x) z) := by
  let T := euc2ProdToEuc4CLM.comp (euc4SndCLM.prod euc4FstCLM)
  have hT : Injective T := by
    intro a b he
    have h := euc4ProdCLE.symm.injective he
    have h₁ := congrArg (fun p : Euc 2 × Euc 2 => p.2) h
    have h₂ := congrArg (fun p : Euc 2 × Euc 2 => p.1) h
    exact euc4ProdCLE.injective (Prod.ext h₁ h₂)
  have heq : cdx25B2_swapArrival x = fun z => euc2ProdToEuc4 (x,0)+T z := by
    funext z
    change euc2ProdToEuc4 (x+euc4SndCLM z,euc4FstCLM z) =
      euc2ProdToEuc4CLM (x,0)+euc2ProdToEuc4CLM (euc4SndCLM z,euc4FstCLM z)
    rw [← map_add]
    change euc2ProdToEuc4 (x+euc4SndCLM z,euc4FstCLM z) =
      euc2ProdToEuc4 (x+euc4SndCLM z,0+euc4FstCLM z)
    rw [zero_add]
  rw [heq]
  refine ⟨contDiff_const.add T.contDiff,fun z => ?_⟩
  rw [(T.hasFDerivAt.const_add _).fderiv]
  exact ⟨hT,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hT⟩

#print axioms cdx25B2_actual_neck_chart
#print axioms cdx25B2_swapArrival_regular
end Poincare4DModern.Core
