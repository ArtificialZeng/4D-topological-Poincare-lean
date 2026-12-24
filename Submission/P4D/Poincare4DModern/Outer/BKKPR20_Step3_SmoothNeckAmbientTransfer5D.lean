import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckSourceBounds5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transfer of a regular Euclidean source neck through a smooth ambient
map regular on the neck. The manifold local-injectivity field follows from
the derivative and fixed local sphere stereographic inverse. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

section Transfer
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- In fixed local sphere coordinates, the source neck map is smooth at
every nonpolar sphere parameter. -/
theorem neckModelMapZ_local_contDiffAt (c ε : ℝ) (p : SphereS2 × ClosedD2)
    (hLat : |p.1.1 2| < 1) :
    ContDiffAt ℝ ∞
      (fun z : Euc4 => neckModelMapZ c ε (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,
        (euc4ToEuc2Prod z).2)) (euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1)) := by
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1)
  have hρ : 0<p.1.1 0^2+p.1.1 1^2 := by
    have hs := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp p.1.2)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at hs
    simp only [Real.norm_eq_abs,sq_abs,one_pow] at hs
    have hh := abs_lt.mp hLat
    nlinarith [mul_pos (show 0<1-p.1.1 2 by linarith) (show 0<1+p.1.1 2 by linarith)]
  have hp0 : sphereLocalParam4D p.1 (euc4ToEuc2Prod z₀).1 = p.1.1 := by
    simp [z₀,sphereLocalParam4D_apply_coord]
  refine ContDiffAt.comp (g := neckModelMapZ c ε) (f := fun z : Euc4 =>
    (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)) z₀
    (contDiffAt_neckModelMapZ c ε (by rw [hp0];exact hρ)) ?_
  exact (((contDiff_sphereLocalParam4D p.1).comp euc4ToEuc2ProdCLE_A6.contDiff.fst).prodMk
    euc4ToEuc2ProdCLE_A6.contDiff.snd).contDiffAt

/-- An ambient map with bijective chart derivative composes with a regular
source neck to give a regular framed neck in the actual manifold. -/
theorem neckModelMapZ_manifold_bij
    {ψ : Euc4 → M} (hψ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ)
    (c ε : ℝ) (p : SphereS2 × ClosedD2) (hLat : |p.1.1 2| < 1)
    (hbij_source : Function.Bijective (fderiv ℝ (fun z : Euc4 =>
      neckModelMapZ c ε (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2))
      (euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1))))
    (hbij_ψ : Function.Bijective (fderiv ℝ
      (chartAt Euc4 (ψ (neckModelMapZ c ε (p.1.1,p.2.1))) ∘ ψ)
      (neckModelMapZ c ε (p.1.1,p.2.1)))) :
    Function.Bijective (fderiv ℝ
      (chartAt Euc4 (ψ (neckModelMapZ c ε (p.1.1,p.2.1))) ∘
        fun z : Euc4 => ψ (neckModelMapZ c ε (sphereLocalParam4D p.1
          (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)))
      (euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1))) := by
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1)
  let g : Euc4 → Euc4 := fun z =>
    neckModelMapZ c ε (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)
  have hg0 : g z₀ = neckModelMapZ c ε (p.1.1,p.2.1) := by simp [g,z₀,sphereLocalParam4D_apply_coord]
  let e := chartAt Euc4 (ψ (g z₀))
  have hcont : ContDiffAt ℝ ∞ (e ∘ ψ) (g z₀) := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (ψ (g z₀)) :
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ M)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))).comp _ hψ.contMDiffAt)
  have hg : DifferentiableAt ℝ g z₀ :=
    (neckModelMapZ_local_contDiffAt c ε p hLat).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ
    ((chartAt Euc4 (ψ (neckModelMapZ c ε (p.1.1,p.2.1))) ∘ ψ) ∘ g) z₀)
  rw [← hg0]
  change Function.Bijective (fderiv ℝ ((e ∘ ψ) ∘ g) z₀)
  rw [fderiv_comp z₀ (hcont.differentiableAt (by simp)) hg]
  exact (hg0 ▸ hbij_ψ).comp hbij_source

/-- Local injectivity follows from the same chart derivative already required
in the smooth double-tube type; no further geometric assumption is needed. -/
theorem neckModelMapZ_manifold_local_inj
    {ψ : Euc4 → M} (hψ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ)
    (c ε : ℝ) (p : SphereS2 × ClosedD2) (hLat : |p.1.1 2| < 1)
    (hbij : Function.Bijective (fderiv ℝ
      (chartAt Euc4 (ψ (neckModelMapZ c ε (p.1.1,p.2.1))) ∘
        fun z : Euc4 => ψ (neckModelMapZ c ε (sphereLocalParam4D p.1
          (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)))
      (euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1)))) :
    ∃ U ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 =>
      ψ (neckModelMapZ c ε (q.1.1,q.2.1))) U := by
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1)
  let g : Euc4 → M := fun z => ψ (neckModelMapZ c ε (sphereLocalParam4D p.1
          (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2))
  have hg0 : g z₀ = ψ (neckModelMapZ c ε (p.1.1,p.2.1)) := by simp [g,z₀,sphereLocalParam4D_apply_coord]
  have hg : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ g z₀ :=
    hψ.contMDiffAt.comp _ (neckModelMapZ_local_contDiffAt c ε p hLat).contMDiffAt
  have hbij' : Function.Bijective (fderiv ℝ (chartAt Euc4 (g z₀) ∘ g) z₀) := by
    rw [hg0]; exact hbij
  obtain ⟨U,hU,hi⟩ := locally_inj_of_bijective_fderiv hg hbij'
  let coords : SphereS2 × ClosedD2 → Euc4 := fun q =>
    euc2ProdToEuc4 (sphereLocalInv4D p.1 q.1.1,q.2.1)
  have hfst : ContinuousAt (fun q : SphereS2 × ClosedD2 => q.1.1) p :=
    (continuous_subtype_val.comp continuous_fst).continuousAt
  have hsnd : ContinuousAt (fun q : SphereS2 × ClosedD2 => q.2.1) p :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have hfc : ContinuousAt (fun q : SphereS2 × ClosedD2 => sphereLocalInv4D p.1 q.1.1) p :=
    by
      simpa [Function.comp_def] using
        (ContinuousAt.comp (x:=p) (f:=fun q : SphereS2 × ClosedD2 => (q.1.1 : Euc 3))
          (g:=sphereLocalInv4D p.1) (contDiffAt_sphereLocalInv4D p.1).continuousAt hfst)
  have hc : ContinuousAt coords p :=
    euc4ToEuc2ProdCLE_A6.symm.continuous.continuousAt.comp (hfc.prodMk hsnd)
  have hcp : coords p=z₀ := by simp [coords,z₀,sphereLocalInv4D_self]
  have hden : ∀ᶠ q : SphereS2 × ClosedD2 in 𝓝 p,
      if 0≤p.1.1 2 then 1+q.1.1 2≠0 else 1-q.1.1 2≠0 := by
    have hlatCont : Continuous (fun q : SphereS2 × ClosedD2 => q.1.1 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)
    by_cases hp : 0≤p.1.1 2
    · simp only [hp,if_true]
      exact (isOpen_ne.preimage (continuous_const.add hlatCont)).mem_nhds (by change 1+p.1.1 2≠0;linarith)
    · simp only [hp,if_false]
      exact (isOpen_ne.preimage (continuous_const.sub hlatCont)).mem_nhds
        (by change 1-p.1.1 2≠0;push Not at hp;linarith)
  let V := coords ⁻¹' U ∩ {q : SphereS2 × ClosedD2 |
      if 0≤p.1.1 2 then 1+q.1.1 2≠0 else 1-q.1.1 2≠0}
  refine ⟨V,Filter.inter_mem (hc.preimage_mem_nhds (hcp.symm ▸ hU)) hden,?_⟩
  intro a ha b hb hEq
  have hpar_a := sphereLocalParam4D_sphereLocalInv4D p.1 a.1.2 ha.2
  have hpar_b := sphereLocalParam4D_sphereLocalInv4D p.1 b.1.2 hb.2
  have hg_a : g (coords a)=ψ (neckModelMapZ c ε (a.1.1,a.2.1)) := by
    simp [g,coords,hpar_a]
  have hg_b : g (coords b)=ψ (neckModelMapZ c ε (b.1.1,b.2.1)) := by
    simp [g,coords,hpar_b]
  have hcoord := hi ha.1 hb.1 (hg_a.trans (hEq.trans hg_b.symm))
  have hprod := congrArg euc4ToEuc2Prod hcoord
  simp only [coords,euc4ToEuc2Prod_euc2ProdToEuc4,Prod.mk.injEq] at hprod
  exact Prod.ext (Subtype.ext (by rw [← hpar_a,← hpar_b,hprod.1])) (Subtype.ext hprod.2)

end Transfer
#print axioms neckModelMapZ_manifold_bij
#print axioms neckModelMapZ_manifold_local_inj

end Poincare4DModern.Outer
