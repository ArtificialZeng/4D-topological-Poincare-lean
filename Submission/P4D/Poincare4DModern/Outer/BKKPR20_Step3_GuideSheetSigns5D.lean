import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideSheetTransverse5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideTubeFamily5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The orientation factor of a chosen sheet parameter plane, and of the
vertical guide chart relative to that plane, is constant on the whole
connected guide. Both actual signed transverse intersections are therefore
transported with the same multiplier. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section Strip
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  (g : AnnularCInfFramedSphere M ∅) (n : SphereS2) (φ : Euc 2≃ₜEuc 2)

def step3ActualSheetParam (u : Euc 2) : SphereS2 :=
  ⟨sphereReflectTo n (sphereS2HemispherePlus (φ u)),sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩

def step3ActualSheetMap (u : Euc 2) : M := g.extMap (sphereReflectTo n (sphereS2HemispherePlus (φ u)),0)

lemma step3ActualSheetMap_core (u : Euc 2) : step3ActualSheetMap g n φ u = g.core (step3ActualSheetParam n φ u) :=
  g.extMap_eq (step3ActualSheetParam n φ u) ⟨0,mem_closedBall_self zero_le_one⟩

lemma step3ActualSheetMap_range : Set.range (step3ActualSheetMap g n φ) ⊆ Set.range g.core := by
  rintro _ ⟨u,rfl⟩; exact ⟨step3ActualSheetParam n φ u,(step3ActualSheetMap_core g n φ u).symm⟩

lemma step3ActualSheetMap_regular
    (hg : ∀ (w : SphereS2) (v : ClosedD2),Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (w,v)) ∘ annularSphereLocalFramedMap4D g w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ.symm) :
    ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (step3ActualSheetMap g n φ) ∧
      ∀ u,Function.Injective (fderiv ℝ (chartAt Euc4 (step3ActualSheetMap g n φ u) ∘ step3ActualSheetMap g n φ) u) := by
  let ψ : Euc4→M := fun z => g.extMap (sphereReflectTo n
    (sphereS2HemispherePlus (flipEuc2 false (φ (euc4ToEuc2Prod z).1))),(euc4ToEuc2Prod z).2)
  have hflip (u : Euc 2) : flipEuc2 false u=u := by ext i;fin_cases i <;> simp [flipEuc2]
  obtain ⟨hψc,hψb⟩ := annular_sphere_stereo_framing_regular_S3 g hg n false φ hφ
    (stage3_strip_base_diffeo_regular φ hφ hφ')
  have heq : step3ActualSheetMap g n φ = ψ ∘ euc4IncL_A6 := by
    funext u
    change step3ActualSheetMap g n φ u = ψ (euc2ProdToEuc4 (u,0))
    unfold ψ
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,hflip]
    rfl
  rw [heq]
  refine ⟨hψc.comp euc4IncL_A6.contDiff.contMDiff,?_⟩
  intro u
  have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (chartAt Euc4 (ψ (euc4IncL_A6 u))) (ψ (euc4IncL_A6 u)) :=
    (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=ψ (euc4IncL_A6 u))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
  have hψdiff : DifferentiableAt ℝ (chartAt Euc4 (ψ (euc4IncL_A6 u)) ∘ ψ) (euc4IncL_A6 u) :=
    (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hψc.contMDiffAt)).differentiableAt (by simp)
  change Function.Injective (fderiv ℝ ((chartAt Euc4 (ψ (euc4IncL_A6 u)) ∘ ψ) ∘ euc4IncL_A6) u)
  rw [(hψdiff.hasFDerivAt.comp u euc4IncL_A6.hasFDerivAt).fderiv]
  exact (hψb u 0 (by simp)).1.comp (fun v w he => by
    have hh := congrArg euc4PrjL_A6 he
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (v,0))).1 = (euc4ToEuc2Prod (euc2ProdToEuc4 (w,0))).1 at hh
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] at hh
    exact hh)

/-- The signed multiplier of the entire reflected strip chart relative to
oriented hemisphere coordinates is independent of the point of the strip. -/
theorem step3ActualSheetMap_sign_factor
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ.symm) :
    ∃ ε : ℤ,(ε=1 ∨ ε = -1) ∧
      ∀ (orient : SmoothOrientation4D M) (f : Euc 2→M) (y u : Euc 2),
        f y=g.core (step3ActualSheetParam n φ u) →
        manifoldTransverseSign4D orient f (step3ActualSheetMap g n φ) y u =
          ε * manifoldTransverseSign4D orient f (annularSphereLocalCoreMap4D g (step3ActualSheetParam n φ u))
            y (sphereLocalCoord4D (step3ActualSheetParam n φ u)) := by
  have hφb := stage3_strip_base_diffeo_regular φ hφ hφ'
  obtain ⟨εφ,hεφ,hsgn⟩ := stage3_const_sign_of_regular_plane_map φ hφ hφb
  obtain ⟨εn,hεn,hs⟩ := annular_sphere_plus_constant_sign_S3 n
  refine ⟨εφ*εn,?_,?_⟩
  · rcases hεφ with h|h <;> rcases hεn with hh|hh <;> simp [h,hh]
  intro orient f y u he
  let ψ : Euc 2→M := fun t => g.extMap (sphereReflectTo n (sphereS2HemispherePlus t),0)
  have hψc : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ ψ :=
    g.contMDiffOn_extMap.comp_contMDiff
      ((((contDiff_sphereReflectTo n).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff)
      (fun t => mem_annularSphereDomain_of_sphere ⟨_,sphereReflectTo_mem_sphere n (sphereS2HemispherePlus_mem_sphere t)⟩ _)
  have hψu : ψ (φ u)=f y := (step3ActualSheetMap_core g n φ u).trans he.symm
  have hψdiff : DifferentiableAt ℝ (chartAt Euc4 (ψ (φ u)) ∘ ψ) (φ u) := by
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (chartAt Euc4 (ψ (φ u))) (ψ (φ u)) :=
      (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=ψ (φ u))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hψc.contMDiffAt)).differentiableAt (by simp)
  have h := hs orient g f (φ u) y he.symm
  change manifoldTransverseSign4D orient ψ f (φ u) y = εn *
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g (step3ActualSheetParam n φ u)) f
      (sphereLocalCoord4D (step3ActualSheetParam n φ u)) y at h
  have hcore : annularSphereLocalCoreMap4D g (step3ActualSheetParam n φ u)
      (sphereLocalCoord4D (step3ActualSheetParam n φ u)) = f y := by
    rw [annularSphereLocalCoreMap4D_apply_coord]; exact he.symm
  rw [manifoldTransverseSign4D_swap_s3b orient (show step3ActualSheetMap g n φ u=f y from hψu)]
  change manifoldTransverseSign4D orient (ψ ∘ φ) f u y = _
  rw [manifoldTransverseSign4D_comp_diffeo_left orient hψdiff (hφ.differentiable (by simp) u)
    ((det_ne_zero_iff_bijective _).mpr (hφb u)),hsgn]
  rw [show manifoldTransverseSign4D orient ψ f (φ u) y = _ from h]
  rw [manifoldTransverseSign4D_swap_s3b orient hcore.symm]
  ring

end Strip

section GuideSign
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (g : AnnularCInfFramedSphere M ∅)
    (hg : ∀ w v,Function.Bijective (fderiv ℝ (chartAt Euc4 (g.framing (w,v)) ∘ annularSphereLocalFramedMap4D g w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (n : SphereS2) (φ : Euc 2≃ₜEuc 2) (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ.symm)
    {U : Set Euc4} (hU : IsOpen U) (E : Euc4→M) (inv : M→Euc4)
    (hE : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E) (hV : IsOpen (E '' U))
    (hInv : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (E '' U))
    (hEi : ∀ z∈U,inv (E z)=z) (hiE : ∀ y∈E '' U,E (inv y)=y) (hiU : ∀ y∈E '' U,inv y∈U)
    (hSheet : ∀ z∈U,E z∈Set.range g.core ↔ z 0=0 ∧ z 1=0)
    (hAxis : step3GuideAxis⊆U)
    (hguide : ∀ s∈Set.Icc (-1:ℝ) 1,E (step3GuideAxisParam s)=step3ActualSheetMap g n φ (WithLp.toLp 2 ![s,(0:ℝ)]))

include hg hφ hφ' hU hE hV hInv hEi hiE hiU hSheet hAxis hguide

/-- One sign multiplier works at both actual guide endpoints, with respect
to the actual oriented attaching sphere, for any transverse partner. -/
theorem step3GuideSheet_sign_factor_constant :
    ∃ ε : ℤ, (ε=1 ∨ ε = -1) ∧
      ∀ (s : ℝ), s∈Set.Icc (-1:ℝ) 1 → ∀ (f : Euc 2→M) (y : Euc 2),
        let u : Euc 2 := WithLp.toLp 2 ![s,(0:ℝ)]
        let w := step3ActualSheetParam n φ u
        f y=g.core w →
        manifoldTransverseSign4D orient f (fun v : Euc 2=>E (step3GuideAxisParam s+euc4IncR_A6 v)) y 0 =
          ε * manifoldTransverseSign4D orient f (annularSphereLocalCoreMap4D g w) y (sphereLocalCoord4D w) := by
  obtain ⟨ha,har⟩ := step3ActualSheetMap_regular g n φ hg hφ hφ'
  obtain ⟨εA,hεA,hA⟩ := step3ActualSheetMap_sign_factor g n φ hφ hφ'
  let a := step3ActualSheetMap g n φ
  let T := euc4PrjR_A6 ∘ inv ∘ a
  let O := a ⁻¹' (E '' U)
  have hOo : IsOpen O := hV.preimage ha.continuous
  have hTc : ContDiffOn ℝ ∞ T O := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact euc4PrjR_A6.contDiff.contMDiff.comp_contMDiffOn (hInv.comp ha.contMDiffOn (mapsTo_preimage _ _))
  let l := fun s : ℝ => (WithLp.toLp 2 ![s,(0:ℝ)] : Euc 2)
  let S := l '' Set.Icc (-1:ℝ) 1
  have hSc : IsPreconnected S := isPreconnected_Icc.image l
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> first | exact continuous_const | exact continuous_id)).continuousOn
  have hSO : S⊆O := by
    rintro _ ⟨s,hs,rfl⟩
    change step3ActualSheetMap g n φ (WithLp.toLp 2 ![s,(0:ℝ)])∈E '' U
    rw [← hguide s hs]; exact ⟨step3GuideAxisParam s,hAxis ⟨s,hs,rfl⟩,rfl⟩
  have htransition (s : ℝ) (hs : s∈Set.Icc (-1:ℝ) 1) :=
    step3GuideSheet_transition hU E inv hE hV hInv hEi hiE hiU hSheet a ha
      (step3ActualSheetMap_range g n φ) (l s) (step3GuideAxisParam s) (hAxis ⟨s,hs,rfl⟩)
      (hguide s hs).symm (har (l s))
  have hreg : ∀ u∈S,LinearMap.det (fderiv ℝ T u).toLinearMap≠0 := by
    rintro _ ⟨s,hs,rfl⟩
    exact (det_ne_zero_iff_bijective _).mpr (htransition s hs).2.1
  let εT : ℤ := if 0<LinearMap.det (fderiv ℝ T (l 0)).toLinearMap then 1 else -1
  have hεT : εT=1 ∨ εT= -1 := by unfold εT;split_ifs <;> simp
  have hconst (s : ℝ) (hs : s∈Set.Icc (-1:ℝ) 1) :
      (if 0<LinearMap.det (fderiv ℝ T (l s)).toLinearMap then (1:ℤ) else -1)=εT := by
    have hh := step3_derivativeDet_same_sign_of_preconnected hOo hSc hSO hTc hreg
      (show l s∈S from ⟨s,hs,rfl⟩) (show l 0∈S from ⟨0,by norm_num,rfl⟩)
    simp only [εT,hh]
  have hεTsq : εT*εT=1 := by rcases hεT with h|h <;> simp [h]
  refine ⟨εT*εA,?_,?_⟩
  · rcases hεT with h|h <;> rcases hεA with hh|hh <;> simp [h,hh]
  intro s hs f y u w he
  have h := step3GuideSheet_sign_relation hU E inv hE hV hInv hEi hiE hiU hSheet a ha
    (step3ActualSheetMap_range g n φ) (l s) (step3GuideAxisParam s) (hAxis ⟨s,hs,rfl⟩)
    (hguide s hs).symm (har (l s)) orient f y (he.trans (step3ActualSheetMap_core g n φ u).symm)
  have h' := hA orient f y u he
  change manifoldTransverseSign4D orient f a (y : Euc 2) (l s) = _ at h
  change manifoldTransverseSign4D orient f a y (l s) = _ at h'
  rw [hconst s hs] at h
  have heq := h.symm.trans h'
  calc _ = (εT*εT)*manifoldTransverseSign4D orient f (fun v:Euc 2=> E (step3GuideAxisParam s+euc4IncR_A6 v)) y 0 := by rw [hεTsq,one_mul]
    _ = εT*(εA*manifoldTransverseSign4D orient f (annularSphereLocalCoreMap4D g w) y (sphereLocalCoord4D w)) := by rw [mul_assoc,heq]
    _ = _ := by ring

end GuideSign
section ChosenArc
variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  (orient : SmoothOrientation4D M) {r : M→HalfLine} {δ : ControlRadius} {ι χ κ : Type}
  (S : AnnularSphereCollarDualSystem r δ ι κ)
  {pair : χ→ι} {x : χ→Bool→SphereS2} {Z : ι→Set SphereS2}
  (X : Step3SphereArcStrips5D pair x (fun i => (step3GuideRegion S i)ᶜ ∪ Z i)) (k : χ)

/-- Specialized to an actual strip returned by the guide family theorem:
the multiplier is shared by the two prescribed endpoint parameters. -/
theorem step3GuideArc_endpoint_signs
    {ρ : ℝ} (hρ : 0<ρ) (E : Euc4→M) (inv : M→Euc4)
    (hE : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E)
    (hV : IsOpen (E '' Metric.thickening ρ step3GuideAxis))
    (hInv : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (E '' Metric.thickening ρ step3GuideAxis))
    (hEi : ∀ z∈Metric.thickening ρ step3GuideAxis,inv (E z)=z)
    (hiE : ∀ y∈E '' Metric.thickening ρ step3GuideAxis,E (inv y)=y)
    (hiU : ∀ y∈E '' Metric.thickening ρ step3GuideAxis,inv y∈Metric.thickening ρ step3GuideAxis)
    (hSheet : ∀ z∈Metric.thickening ρ step3GuideAxis,E z∈Set.range (S.sph (pair k)).core ↔ z 0=0 ∧ z 1=0)
    (haxis : ∀ s : ℝ,E (step3GuideAxisParam s)=step3GuideArcPt S X k s) :
    ∃ ε : ℤ,(ε=1 ∨ ε= -1) ∧ ∀ (b : Bool) (f : Euc 2→M) (y : Euc 2),
      f y=(S.sph (pair k)).core (x k b) →
      manifoldTransverseSign4D orient f (fun v : Euc 2 => E (step3GuideAxisParam (if b then 1 else -1)+euc4IncR_A6 v)) y 0 =
        ε * manifoldTransverseSign4D orient f (annularSphereLocalCoreMap4D (S.sph (pair k)) (x k b)) y (sphereLocalCoord4D (x k b)) := by
  let φ := stripChartDiffeo_S3 (X.radius (pair k)) (X.radius_pos (pair k)) (X.map (pair k)) (X.height k) false
  have hp (s : ℝ) : step3ActualSheetParam (X.north (pair k)) φ (WithLp.toLp 2 ![s,(0:ℝ)]) = X.arcPt k s := by
    apply Subtype.ext
    simp [step3ActualSheetParam,φ,stripChartDiffeo_S3,stage3ArcAffine,Step3SphereArcStrips5D.arcPt,Step3SphereArcStrips5D.chartParam]
  have hguide (s : ℝ) (hs : s∈Set.Icc (-1:ℝ) 1) :
      E (step3GuideAxisParam s)=step3ActualSheetMap (S.sph (pair k)) (X.north (pair k)) φ (WithLp.toLp 2 ![s,(0:ℝ)]) := by
    rw [haxis,step3ActualSheetMap_core,hp]; rfl
  obtain ⟨ε,hε,hmul⟩ := step3GuideSheet_sign_factor_constant orient (S.sph (pair k)) (S.sph_bij (pair k))
    (X.north (pair k)) φ
    (stripChartDiffeo_S3_contDiff (X.radius_pos (pair k)) (X.map_cd (pair k)) (X.height k) false)
    (stripChartDiffeo_S3_symm_contDiff (X.radius_pos (pair k)) (X.map_inv_cd (pair k)) (X.height k) false)
    Metric.isOpen_thickening E inv hE hV hInv hEi hiE hiU hSheet (Metric.self_subset_thickening hρ _) hguide
  refine ⟨ε,hε,?_⟩
  intro b f y he
  have hpt := X.arcPt_endpoint k b
  have h := hmul (if b then 1 else -1) (by cases b <;> norm_num) f y
  dsimp only at h
  rw [hp,hpt] at h
  exact h he

end ChosenArc

#print axioms step3GuideSheet_sign_factor_constant
#print axioms step3GuideArc_endpoint_signs
end Poincare4DModern.Outer
