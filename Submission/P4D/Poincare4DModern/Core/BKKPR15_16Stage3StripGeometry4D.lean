import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Regularity of the stereographic framing on the entire spherical arc chart.
The proof works at every parameter whose normal coordinate is in the prescribed
framing disk, not merely in a neighborhood of the central pole. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Full reflected stereographic parametrization of an immersed framed sphere.
Unlike the pole-chart construction, the derivative statement applies along an
arbitrary guiding arc contained in this stereographic chart. -/
theorem stage3_sphere_stereo_framing_regular
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (u₀ : SphereS2) (flip_b : Bool) :
    let ψ_g : Euc4 → M := fun z =>
      g.extMap (sphereReflectTo u₀ (sphereS2HemispherePlus (flipEuc2 flip_b (euc4ToEuc2Prod z).1)),
        (euc4ToEuc2Prod z).2)
    (ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ_g) ∧
    ∀ (q w : Euc 2), ‖w‖ ≤ 1 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ_g (euc2ProdToEuc4 (q, w))) ∘ ψ_g)
        (euc2ProdToEuc4 (q, w))) := by
  intro ψ_g
  refine ⟨g.contMDiff_extMap.comp
      ((((contDiff_sphereReflectTo u₀).comp
        (contDiff_sphereS2HemispherePlus.comp (flipEuc2_contDiff flip_b))).comp
          (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff, ?_⟩
  intro q w hw
  obtain ⟨hh_q, hh_cd, hh_bij, hh_ev⟩ := sphereHemispherePlus_bijective_coord u₀ flip_b q
  let ψ_s : Euc 2 → Euc 3 := fun u => sphereReflectTo u₀ (sphereS2HemispherePlus (flipEuc2 flip_b u))
  let y : SphereS2 := ⟨ψ_s q, sphereReflectTo_mem_sphere u₀ (sphereS2HemispherePlus_mem_sphere _)⟩
  let v : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr hw⟩
  let h : Euc 2 → Euc 2 := fun u =>
    if 0 ≤ y.1 2 then WithLp.toLp 2 ![ψ_s u 0 / (1 + ψ_s u 2), ψ_s u 1 / (1 + ψ_s u 2)]
    else WithLp.toLp 2 ![ψ_s u 0 / (1 - ψ_s u 2), -(ψ_s u 1 / (1 - ψ_s u 2))]
  let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (h (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  set z0 : Euc4 := euc2ProdToEuc4 (q, w)
  have hval : ψ_g z0 = g.framing (y, v) := by
    dsimp only [ψ_g, z0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact g.extMap_eq y v
  have hTz0 : T z0 = euc2ProdToEuc4 (sphereLocalCoord4D y, v.1) := by
    dsimp only [T, z0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact congrArg euc2ProdToEuc4 (Prod.ext hh_q rfl)
  have hfst_z0 : (euc4ToEuc2Prod z0).1 = q := by dsimp only [z0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hev : ψ_g =ᶠ[𝓝 z0] (sphereLocalFramedMap4D g y) ∘ T := by
    have hcont : ContinuousAt (fun z : Euc4 => (euc4ToEuc2Prod z).1) z0 :=
      (continuous_fst.comp continuous_euc4ToEuc2Prod).continuousAt
    have hh_ev' : ∀ᶠ u in 𝓝 q, sphereLocalParam4D y (h u) = ψ_s u := hh_ev
    filter_upwards [hcont.eventually (hfst_z0 ▸ hh_ev')] with z hz
    dsimp only [ψ_g, Function.comp_apply, sphereLocalFramedMap4D, T]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact congrArg (fun p => g.extMap (p, (euc4ToEuc2Prod z).2)) hz.symm
  have hT_hfd : HasFDerivAt T
      ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        (((fderiv ℝ h q).prodMap (ContinuousLinearMap.id ℝ (Euc 2))).comp
          (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z0 := by
    let Fh : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => (h p.1, p.2)
    have hd1 : HasFDerivAt (h ∘ Prod.fst)
        ((fderiv ℝ h q).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (q, w) :=
      (hh_cd.differentiableAt (by simp)).hasFDerivAt.comp (q, w) hasFDerivAt_fst
    have hFh : HasFDerivAt Fh ((fderiv ℝ h q).prodMap (ContinuousLinearMap.id ℝ (Euc 2))) (q, w) :=
      hd1.prodMk hasFDerivAt_snd
    have h0 : euc4ProdCLE z0 = (q, w) := euc4ToEuc2Prod_euc2ProdToEuc4 _
    exact euc4ProdCLE.symm.hasFDerivAt.comp z0 ((h0 ▸ hFh).comp z0 euc4ProdCLE.hasFDerivAt)
  have hT_bij : Function.Bijective (fderiv ℝ T z0) := by
    rw [hT_hfd.fderiv]
    exact euc4ProdCLE.symm.bijective.comp ((hh_bij.prodMap Function.bijective_id).comp euc4ProdCLE.bijective)
  rw [hval, (hev.fun_comp (chartAt Euc4 (g.framing (y, v)))).fderiv_eq]
  let c := chartAt Euc4 (g.framing (y, v))
  have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hg_loc_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g y) := by
    have hp_cd : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
      unfold sphereLocalParam4D
      by_cases hz : 0 ≤ y.1 2
      · simpa [hz] using contDiff_sphereS2HemispherePlus
      · simp only [hz, ↓reduceIte]; unfold sphereS2HemisphereMinusOriented
        refine contDiff_sphereS2HemisphereMinus.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_))
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
    exact g.contMDiff_extMap.comp
      ((hp_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff
  have hsrc : sphereLocalFramedMap4D g y (T z0) = g.framing (y, v) := by
    have h1 := hev.self_of_nhds; dsimp only [Function.comp_apply] at h1; rw [← h1, hval]
  have hdiff : DifferentiableAt ℝ (c ∘ sphereLocalFramedMap4D g y) (T z0) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt
        (c.open_source.mem_nhds (hsrc ▸ mem_chart_source _ _))).comp (T z0) hg_loc_sm.contMDiffAt)).differentiableAt (by simp)
  have hchain : fderiv ℝ (c ∘ (sphereLocalFramedMap4D g y ∘ T)) z0 =
      (fderiv ℝ (c ∘ sphereLocalFramedMap4D g y) (T z0)).comp (fderiv ℝ T z0) :=
    fderiv_comp z0 hdiff hT_hfd.differentiableAt
  rw [hchain, hTz0]
  exact (hg_bij y v).comp hT_bij

/-- Keeping the normal coordinates fixed lifts a base-coordinate change to the
four dimensional framing parameter. -/
def stage3StripBaseLift (φ : Euc 2 → Euc 2) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (φ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

/-- The base change of a regular framing remains regular at every point of its
domain where the changed base map has invertible derivative. -/
theorem stage3_strip_baseLift_regular (φ : Euc 2 → Euc 2)
    (hφ : ContDiff ℝ ∞ φ)
    (hbφ : ∀ q, Function.Bijective (fderiv ℝ φ q)) :
    ContDiff ℝ ∞ (stage3StripBaseLift φ) ∧
      ∀ z, Function.Bijective (fderiv ℝ (stage3StripBaseLift φ) z) := by
  refine ⟨euc4ProdCLE.symm.contDiff.comp
    (((hφ.comp contDiff_fst).prodMk contDiff_snd).comp euc4ProdCLE.contDiff), ?_⟩
  intro z
  let q := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  let Fh : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => (φ p.1, p.2)
  have hd1 : HasFDerivAt (φ ∘ Prod.fst)
      ((fderiv ℝ φ q).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (q, w) :=
    (hφ.differentiable (by simp) q).hasFDerivAt.comp (q, w) hasFDerivAt_fst
  have hFh : HasFDerivAt Fh ((fderiv ℝ φ q).prodMap
      (ContinuousLinearMap.id ℝ (Euc 2))) (q, w) :=
    hd1.prodMk hasFDerivAt_snd
  have h0 : euc4ProdCLE z = (q, w) := rfl
  have hfd : HasFDerivAt (stage3StripBaseLift φ)
      ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        (((fderiv ℝ φ q).prodMap (ContinuousLinearMap.id ℝ (Euc 2))).comp
          (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z :=
    euc4ProdCLE.symm.hasFDerivAt.comp z ((h0 ▸ hFh).comp z euc4ProdCLE.hasFDerivAt)
  rw [hfd.fderiv]
  exact euc4ProdCLE.symm.bijective.comp (((hbφ q).prodMap Function.bijective_id).comp euc4ProdCLE.bijective)

/-- A smooth invertible base parametrization gives rank four for its product
with the unchanged two normal coordinates. This applies to the explicit
diffeomorphisms chosen for the paired arcs. -/
theorem stage3_strip_base_diffeo_regular (φ : Euc 2 ≃ₜ Euc 2)
    (hφ : ContDiff ℝ ∞ φ) (hφinv : ContDiff ℝ ∞ φ.symm) :
    ∀ q, Function.Bijective (fderiv ℝ φ q) := by
  intro q
  have hcomp : (φ.symm : Euc 2 → Euc 2) ∘ φ = id := funext φ.symm_apply_apply
  have hc := fderiv_comp q (hφinv.differentiable (by simp) (φ q))
    (hφ.differentiable (by simp) q)
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ φ q).toLinearMap := by
    intro v₁ v₂ hv
    have h1 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₁) hc
    have h2 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    have hv' : (fderiv ℝ φ q) v₁ = (fderiv ℝ φ q) v₂ := hv
    rw [h1, h2, hv']
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Regularity of the changed framing map at an arbitrary parameter follows by
the smooth manifold chain rule; no ambient extension of the base change is
required. -/
theorem stage3_strip_regular_of_base_change
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (f : Euc4 → M) (hf : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hbφ : ∀ q, Function.Bijective (fderiv ℝ φ q)) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (f ∘ stage3StripBaseLift φ) ∧
      ∀ z, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (f (stage3StripBaseLift φ z)) ∘ f) (stage3StripBaseLift φ z)) →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((f ∘ stage3StripBaseLift φ) z) ∘ (f ∘ stage3StripBaseLift φ)) z) := by
  have hT := stage3_strip_baseLift_regular φ hφ hbφ
  refine ⟨hf.comp hT.1.contMDiff, ?_⟩
  intro z hz
  let T := stage3StripBaseLift φ
  let c := chartAt Euc4 (f (T z))
  have hcMax : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas _
  have hdf : DifferentiableAt ℝ (c ∘ f) (T z) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas hcMax).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp (T z) hf.contMDiffAt)).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ ((c ∘ f) ∘ T) z)
  rw [fderiv_comp z hdf (hT.1.differentiable (by simp) z)]
  exact hz.comp (hT.2 z)

/-- The disc framing reparametrized by the chosen regular arc base chart. Its
normal-coordinate regularity holds on the full product strip lying in the
original framing domain. -/
theorem stage3_disc_strip_regular
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (F : CInfFramedDisc b)
    (hF : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hbφ : ∀ q, Function.Bijective (fderiv ℝ φ q)) :
    let f : Euc4 → M := F.extMap ∘ stage3StripBaseLift φ
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f ∧
      ∀ q w : Euc 2, ‖φ q‖ ≤ 1 → ‖w‖ ≤ 1 →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (f (euc2ProdToEuc4 (q, w))) ∘ f) (euc2ProdToEuc4 (q, w))) := by
  intro f
  have H := stage3_strip_regular_of_base_change F.extMap F.contMDiff_extMap φ hφ hbφ
  refine ⟨H.1, ?_⟩
  intro q w hq hw
  let p : StandardHandle := (⟨φ q, mem_closedBall_zero_iff.mpr hq⟩,
    ⟨w, mem_closedBall_zero_iff.mpr hw⟩)
  apply H.2
  have heq : stage3StripBaseLift φ (euc2ProdToEuc4 (q,w)) = handleToEuc4 p := by
    unfold stage3StripBaseLift handleToEuc4
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [heq]
  exact hF p

/-- The reflected sphere framing likewise admits the selected regular strip
parameter changes with no shrink-to-pole requirement. -/
theorem stage3_sphere_strip_regular
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : CInfFramedSphere M K)
    (hG : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (n : SphereS2) (flip_b : Bool)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hbφ : ∀ q, Function.Bijective (fderiv ℝ φ q)) :
    let g : Euc4 → M := fun z =>
      G.extMap (sphereReflectTo n (sphereS2HemispherePlus (flipEuc2 flip_b (φ (euc4ToEuc2Prod z).1))),
        (euc4ToEuc2Prod z).2)
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g ∧
      ∀ q w : Euc 2, ‖w‖ ≤ 1 →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (g (euc2ProdToEuc4 (q, w))) ∘ g) (euc2ProdToEuc4 (q, w))) := by
  intro g
  let ψ : Euc4 → M := fun z =>
    G.extMap (sphereReflectTo n (sphereS2HemispherePlus (flipEuc2 flip_b (euc4ToEuc2Prod z).1)),
      (euc4ToEuc2Prod z).2)
  have H := stage3_sphere_stereo_framing_regular G hG n flip_b
  change ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ ∧ _ at H
  have HG := stage3_strip_regular_of_base_change ψ H.1 φ hφ hbφ
  have heq : g = ψ ∘ stage3StripBaseLift φ := by
    funext z
    dsimp [g, ψ, Function.comp_apply, stage3StripBaseLift]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [heq]
  refine ⟨HG.1, ?_⟩
  intro q w hw
  apply HG.2
  have hT : stage3StripBaseLift φ (euc2ProdToEuc4 (q,w)) = euc2ProdToEuc4 (φ q,w) := by
    unfold stage3StripBaseLift
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hT]
  exact H.2 (φ q) w hw

#print axioms stage3_sphere_stereo_framing_regular
#print axioms stage3_strip_baseLift_regular
#print axioms stage3_strip_base_diffeo_regular
#print axioms stage3_strip_regular_of_base_change
#print axioms stage3_disc_strip_regular
#print axioms stage3_sphere_strip_regular
end Poincare4DModern.Core
