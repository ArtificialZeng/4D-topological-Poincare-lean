import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3OrientedStripCollars4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transport Euclidean model transversality through a locally smooth
regular collar map and through the actual selected sphere coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Transport

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- A regular (not necessarily globally injective) collar pushes two
transverse Euclidean model directions to transverse directions in the
ambient manifold. Only equality of the local maps near the selected
parameters is required. -/
theorem stage3_model_transverse_transport
    {Φ : Euc4 → M} {f g : Euc 2 → Euc4} {α β : Euc 2 → M}
    {p q : Euc 2} (hfg : f p = g q)
    (hΦ : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ (f p))
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ (f p)) ∘ Φ) (f p)))
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g q)
    (hα : α =ᶠ[𝓝 p] Φ ∘ f) (hβ : β =ᶠ[𝓝 q] Φ ∘ g)
    (htr : LinearMap.range (fderiv ℝ f p).toLinearMap ⊔
      LinearMap.range (fderiv ℝ g q).toLinearMap = ⊤) :
    IsManifoldTransverseAt 4 α β p q := by
  intro he
  let e := chartAt Euc4 (Φ (f p))
  have hαp : α p = Φ (f p) := hα.self_of_nhds
  have hΦdiff : DifferentiableAt ℝ (e ∘ Φ) (f p) := by
    have he_sm : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (Φ (f p)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Euc4))
        (n := ∞) _) (mem_chart_source _ _)
    exact (contMDiffAt_iff_contDiffAt.mp (he_sm.comp _ hΦ)).differentiableAt (by simp)
  have hαfd : fderiv ℝ (e ∘ α) p =
      (fderiv ℝ (e ∘ Φ) (f p)).comp (fderiv ℝ f p) := by
    rw [(hα.fun_comp e).fderiv_eq]
    exact fderiv_comp p hΦdiff hf
  have hβfd : fderiv ℝ (e ∘ β) q =
      (fderiv ℝ (e ∘ Φ) (f p)).comp (fderiv ℝ g q) := by
    rw [(hβ.fun_comp e).fderiv_eq]
    have h' : DifferentiableAt ℝ (e ∘ Φ) (g q) := hfg ▸ hΦdiff
    rw [show e ∘ (Φ ∘ g) = (e ∘ Φ) ∘ g from rfl,fderiv_comp q h' hg,← hfg]
  change LinearMap.range (fderiv ℝ (chartAt Euc4 (α p) ∘ α) p).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (chartAt Euc4 (α p) ∘ β) q).toLinearMap = ⊤
  rw [hαp]
  change LinearMap.range (fderiv ℝ (e ∘ α) p).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ β) q).toLinearMap = ⊤
  rw [hαfd,hβfd,ContinuousLinearMap.toLinearMap_comp,ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp,LinearMap.range_comp,← Submodule.map_sup,htr,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hbij.2

/-- A smooth regular reparametrization of the second actual surface does
not change its tangent image and hence does not affect transversality. -/
theorem stage3_transverse_transfer_right
    {α β β' : Euc 2 → M} {h : Euc 2 → Euc 2} {p q q' : Euc 2}
    (hqq : h q = q')
    (hh : DifferentiableAt ℝ h q)
    (hbij : Function.Bijective (fderiv ℝ h q))
    (hβ' : ContMDiffAt (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ β' q')
    (hev : β =ᶠ[𝓝 q] β' ∘ h)
    (htr : IsManifoldTransverseAt 4 α β p q) :
    IsManifoldTransverseAt 4 α β' p q' := by
  intro he
  let e := chartAt Euc4 (α p)
  have hβeq : β q = β' q' := by
    have hx := hev.self_of_nhds
    change β q = β' (h q) at hx
    rwa [hqq] at hx
  have hβ'diff : DifferentiableAt ℝ (e ∘ β') (h q) := by
    rw [hqq]
    have hsrc : β' q' ∈ e.source := he ▸ mem_chart_source _ _
    have he_sm : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (β' q') :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Euc4))
        (n := ∞) (α p)) hsrc
    exact (contMDiffAt_iff_contDiffAt.mp (he_sm.comp q' hβ')).differentiableAt (by simp)
  have hfd : fderiv ℝ (e ∘ β) q =
      (fderiv ℝ (e ∘ β') q').comp (fderiv ℝ h q) := by
    rw [(hev.fun_comp e).fderiv_eq]
    rw [show e ∘ (β' ∘ h) = (e ∘ β') ∘ h from rfl,fderiv_comp q hβ'diff hh,hqq]
  have hrange : LinearMap.range (fderiv ℝ (e ∘ β) q).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ β') q').toLinearMap := by
    rw [hfd,ContinuousLinearMap.toLinearMap_comp,LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hbij.2,Submodule.map_top]
  have ht := htr (he.trans hβeq.symm)
  change LinearMap.range (fderiv ℝ (e ∘ α) p).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ β) q).toLinearMap = ⊤ at ht
  change LinearMap.range (fderiv ℝ (e ∘ α) p).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ β') q').toLinearMap = ⊤
  rwa [hrange] at ht

end Transport

section SphereCoordinate

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

/-- The actual sphere parameter of any selected strip coordinate. -/
def sphereStripParam (k : D.κ) (q : Euc 2) : SphereS2 :=
  ⟨sphereReflectTo (D.sphereNorth k) (sphereS2HemispherePlus (D.sphereStripBase k q)),
    sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩

theorem sphereStripCore_param (k : D.κ) (q : Euc 2) :
    D.sphereStripCore k q = (S.G₁ (D.pair k).sphere).core (D.sphereStripParam k q) := by
  have hz : (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (q,0) := by
    ext j; fin_cases j <;> rfl
  unfold sphereStripCore sphereStripMap
  rw [hz,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hflip (p : Euc 2) : flipEuc2 false p = p := by ext j; fin_cases j <;> simp [flipEuc2]
  rw [hflip]
  change (S.G₁ (D.pair k).sphere).extMap ((D.sphereStripParam k q).1,0) =
    (S.G₁ (D.pair k).sphere).core (D.sphereStripParam k q)
  exact (S.G₁ (D.pair k).sphere).extMap_eq (D.sphereStripParam k q) ⟨0,mem_closedBall_self zero_le_one⟩

private lemma sphereStripCore_ev_reparam (k : D.κ) (q : Euc 2) :
    ∃ h : Euc 2 → Euc 2,
      h q = sphereLocalCoord4D (D.sphereStripParam k q) ∧
      ContDiffAt ℝ ∞ h q ∧ Function.Bijective (fderiv ℝ h q) ∧
      D.sphereStripCore k =ᶠ[𝓝 q]
        (sphereLocalCoreMap4D (S.G₁ (D.pair k).sphere) (D.sphereStripParam k q)) ∘ h := by
  let a := D.sphereStripBase k
  let y := D.sphereStripParam k q
  have hflip (p : Euc 2) : flipEuc2 false p = p := by ext j; fin_cases j <;> simp [flipEuc2]
  let ψ : Euc 2 → Euc 3 := fun p => sphereReflectTo (D.sphereNorth k) (sphereS2HemispherePlus p)
  let h : Euc 2 → Euc 2 := fun p =>
    if 0 ≤ y.1 2 then WithLp.toLp 2 ![ψ p 0 / (1 + ψ p 2),ψ p 1 / (1 + ψ p 2)]
    else WithLp.toLp 2 ![ψ p 0 / (1 - ψ p 2),-(ψ p 1 / (1 - ψ p 2))]
  obtain ⟨hh_q,hh_cd,hh_bij,hh_ev⟩ := sphereHemispherePlus_bijective_coord
    (D.sphereNorth k) false (a q)
  have hh₁ : ContDiffAt ℝ ∞ h (a q) := by simpa [h,y,ψ,sphereStripParam,hflip] using hh_cd
  have hh₂ : Function.Bijective (fderiv ℝ h (a q)) := by
    simpa [h,y,ψ,sphereStripParam,hflip] using hh_bij
  have hev : ∀ᶠ p in 𝓝 (a q), sphereLocalParam4D y (h p) = ψ p := by
    simpa [h,y,ψ,sphereStripParam,hflip] using hh_ev
  have ha := D.sphereStripBase_regular k
  refine ⟨h ∘ a,?_,hh₁.comp q ha.1.contDiffAt,?_,?_⟩
  · rfl
  · rw [fderiv_comp q (hh₁.differentiableAt (by simp)) (ha.1.differentiable (by simp) q)]
    exact hh₂.comp (ha.2 q)
  · filter_upwards [ha.1.continuous.continuousAt.eventually hev] with p hp
    have hz : (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (p,0) := by
      ext j; fin_cases j <;> rfl
    dsimp only [Function.comp_apply,sphereStripCore,sphereStripMap]
    rw [hz,euc4ToEuc2Prod_euc2ProdToEuc4,hflip]
    change (S.G₁ (D.pair k).sphere).extMap (ψ (a p),0) =
      (S.G₁ (D.pair k).sphere).extMap (sphereLocalParam4D y (h (a p)),0)
    rw [hp]

/-- Transport actual transversality against the selected sphere strip to
the original sphere-local chart at the exact selected sphere source point. -/
theorem sphereStripCore_transverse_original (k : D.κ) {α : Euc 2 → M} {p q : Euc 2}
    (htr : IsManifoldTransverseAt 4 α (D.sphereStripCore k) p q) :
    IsManifoldTransverseAt 4 α
      (sphereLocalCoreMap4D (S.G₁ (D.pair k).sphere) (D.sphereStripParam k q))
      p (sphereLocalCoord4D (D.sphereStripParam k q)) := by
  obtain ⟨h,hq,hsm,hbij,hev⟩ := D.sphereStripCore_ev_reparam k q
  have hβsm : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞
      (sphereLocalCoreMap4D (S.G₁ (D.pair k).sphere) (D.sphereStripParam k q)) := by
    have hsm : ContDiff ℝ ∞ (sphereLocalParam4D (D.sphereStripParam k q)) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    exact (S.G₁ (D.pair k).sphere).contMDiff_extMap.comp (hsm.prodMk contDiff_const).contMDiff
  exact stage3_transverse_transfer_right hq (hsm.differentiableAt (by simp)) hbij hβsm.contMDiffAt hev htr

end Stage3MixedWhitneyArcs
end SphereCoordinate

#print axioms stage3_model_transverse_transport
#print axioms stage3_transverse_transfer_right
#print axioms Stage3MixedWhitneyArcs.sphereStripCore_transverse_original
end Poincare4DModern.Core
