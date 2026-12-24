import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_AlignedPartnerPoleHits5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Independent orientation choices on a regular annular partner: reversing
the sphere at the south pole changes the core crossing sign, while reversing
only the normal fiber changes the full framing sign but leaves the core
pointwise unchanged. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold RealInnerProductSpace

private lemma reflectZ_twice (w : Euc 3) : reflectZEuc3CLE (reflectZEuc3CLE w)=w :=
  reflectZEuc3CLE.left_inv w

lemma step3_reflectX0_south : reflectX0SphereS2 southPoleS2=southPoleS2 := by
  apply Subtype.ext;ext i;fin_cases i <;> simp [reflectX0SphereS2,reflectX0Euc3CLE,southPoleS2]

/-- Reverse a normal coordinate with the sphere parameter completely fixed. -/
def AnnularCInfFramedSphere.reflectNormal
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) : AnnularCInfFramedSphere M K :=
  G.reverseOrientZ4D.reverseOrientZ

section Orient
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} (G : AnnularCInfFramedSphere M K)

lemma AnnularCInfFramedSphere.reflectNormal_extMap (w : Euc 3) (v : Euc 2) :
    G.reflectNormal.extMap (w,v)=G.extMap (w,reflectV0Euc2CLE v) := by
  change G.extMap (reflectZEuc3CLE (reflectZEuc3CLE w),reflectV0Euc2CLE v)=_
  rw [reflectZ_twice]

lemma AnnularCInfFramedSphere.reflectNormal_framing (w : SphereS2) (v : ClosedD2) :
    G.reflectNormal.framing (w,v)=G.framing (w,reflectV0ClosedD2 v) := by
  change G.framing (reflectZSphereS2 (reflectZSphereS2 w),reflectV0ClosedD2 v)=_
  exact congrArg G.framing (Prod.ext (reflectZSphereS2.left_inv w) rfl)

lemma AnnularCInfFramedSphere.reflectNormal_core : G.reflectNormal.core=G.core := by
  ext w
  change G.reflectNormal.framing (w,⟨0,mem_closedBall_self zero_le_one⟩)=G.framing (w,⟨0,mem_closedBall_self zero_le_one⟩)
  rw [G.reflectNormal_framing]
  congr 1
  exact Prod.ext rfl (Subtype.ext reflectV0Euc2CLE_zero)

lemma AnnularCInfFramedSphere.reflectNormal_coreMap (w : SphereS2) :
    annularSphereLocalCoreMap4D G.reflectNormal w=annularSphereLocalCoreMap4D G w := by
  funext u
  change G.reflectNormal.extMap (sphereLocalParam4D w u,0)=G.extMap (sphereLocalParam4D w u,0)
  rw [G.reflectNormal_extMap,reflectV0Euc2CLE_zero]

lemma AnnularCInfFramedSphere.reflectNormal_range_framing :
    Set.range G.reflectNormal.framing=Set.range G.framing := by
  rw [AnnularCInfFramedSphere.reflectNormal,AnnularCInfFramedSphere.reverseOrientZ_range_framing,
    AnnularCInfFramedSphere.reverseOrientZ4D_range_framing]

lemma AnnularCInfFramedSphere.reflectNormal_bijective_fderiv
    (hG : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (w,v)) ∘ annularSphereLocalFramedMap4D G w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) :
    ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.reflectNormal.framing (w,v)) ∘ annularSphereLocalFramedMap4D G.reflectNormal w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))) :=
  G.reverseOrientZ4D.reverseOrientZ_bijective_fderiv (G.reverseOrientZ4D_bijective_fderiv hG)

lemma AnnularCInfFramedSphere.reverseOrient_range_framing :
    Set.range G.reverseOrient.framing=Set.range G.framing := by
  ext m;constructor
  · rintro ⟨⟨w,v⟩,rfl⟩;exact ⟨(reflectX0SphereS2 w,v),rfl⟩
  · rintro ⟨⟨w,v⟩,rfl⟩
    refine ⟨(reflectX0SphereS2.symm w,v),?_⟩
    change G.framing (reflectX0SphereS2 (reflectX0SphereS2.symm w),v)=_
    rw [reflectX0SphereS2.apply_symm_apply]

lemma AnnularCInfFramedSphere.reverseOrient_range_core :
    Set.range G.reverseOrient.core=Set.range G.core := by
  ext m;constructor
  · rintro ⟨w,rfl⟩;exact ⟨reflectX0SphereS2 w,rfl⟩
  · rintro ⟨w,rfl⟩
    refine ⟨reflectX0SphereS2.symm w,?_⟩
    rw [G.reverseOrient_core,reflectX0SphereS2.apply_symm_apply]

/-- Framing determinant in the canonical ambient chart at the frame value. -/
def step3FrameDet (w : SphereS2) (v : ClosedD2) : ℝ :=
  LinearMap.det (fderiv ℝ (chartAt Euc4 (G.framing (w,v)) ∘ annularSphereLocalFramedMap4D G w)
    (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))).toLinearMap

private lemma step3Frame_diff (w : SphereS2) (v : ClosedD2) :
    DifferentiableAt ℝ (chartAt Euc4 (G.framing (w,v)) ∘ annularSphereLocalFramedMap4D G w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)) := by
  let z := euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)
  have hpt : annularSphereLocalFramedMap4D G w z=G.framing (w,v) := by
    dsimp only [z,annularSphereLocalFramedMap4D,annularLocalFramedMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_apply_coord];exact G.extMap_eq w v
  have hsrc : annularSphereLocalFramedMap4D G w z∈(chartAt Euc4 (G.framing (w,v))).source := by
    rw [hpt];exact mem_chart_source _ _
  have hc := (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (n:=∞) (x:=G.framing (w,v))).contMDiffAt
    ((chartAt Euc4 _).open_source.mem_nhds hsrc)
  exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _
    (contMDiff_annularSphereLocalFramedMap4D G w).contMDiffAt)).differentiableAt (by simp)

private def flipCoord4 (i : Fin 4) : Euc4 ≃L[ℝ] Euc4 :=
  ({ toFun := fun z => WithLp.toLp 2 (fun j => if j=i then -z j else z j)
     invFun := fun z => WithLp.toLp 2 (fun j => if j=i then -z j else z j)
     left_inv := fun z => by ext j; by_cases h:j=i <;> simp [h]
     right_inv := fun z => by ext j; by_cases h:j=i <;> simp [h]
     map_add' := fun a b => by ext j; by_cases h:j=i <;> simp [h];ring
     map_smul' := fun a b => by ext j; by_cases h:j=i <;> simp [h] } : Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv

private lemma flipCoord4_det (i : Fin 4) : LinearMap.det (flipCoord4 i).toLinearMap=-1 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [←LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b (flipCoord4 i).toLinearMap =
      Matrix.diagonal (fun j : Fin 4=>if j=i then (-1:ℝ) else 1) := by
    ext a j
    by_cases h:a=j
    · subst j
      simp [LinearMap.toMatrix_apply,b,flipCoord4,Matrix.diagonal_apply,EuclideanSpace.basisFun_apply]
    · simp [LinearMap.toMatrix_apply,b,flipCoord4,Matrix.diagonal_apply,EuclideanSpace.basisFun_apply,h]
  rw [hm,Matrix.det_diagonal,Fin.prod_univ_four]
  fin_cases i <;> norm_num

lemma step3FrameDet_reflectNormal (w : SphereS2) (v : ClosedD2) :
    step3FrameDet G.reflectNormal w v= -step3FrameDet G w (reflectV0ClosedD2 v) := by
  let R := flipCoord4 (2:Fin 4)
  have hpt : R (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))=
      euc2ProdToEuc4 (sphereLocalCoord4D w,(reflectV0ClosedD2 v).1) := by
    ext i;fin_cases i <;> rfl
  have hf :
      chartAt Euc4 (G.reflectNormal.framing (w,v)) ∘ annularSphereLocalFramedMap4D G.reflectNormal w =
      (chartAt Euc4 (G.framing (w,reflectV0ClosedD2 v)) ∘ annularSphereLocalFramedMap4D G w) ∘ R := by
    funext z
    rw [Function.comp_apply,G.reflectNormal_framing]
    change chartAt Euc4 (G.framing (w,reflectV0ClosedD2 v))
      (G.reflectNormal.extMap (sphereLocalParam4D w (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (G.framing (w,reflectV0ClosedD2 v))
      (G.extMap (sphereLocalParam4D w (euc4ToEuc2Prod (R z)).1,(euc4ToEuc2Prod (R z)).2))
    rw [G.reflectNormal_extMap]
    rfl
  unfold step3FrameDet
  rw [hf, fderiv_comp _ (hpt.symm ▸ step3Frame_diff G w (reflectV0ClosedD2 v)) R.differentiableAt,
    R.hasFDerivAt.fderiv, hpt]
  change LinearMap.det ((fderiv ℝ
    (chartAt Euc4 (G.framing (w,reflectV0ClosedD2 v)) ∘ annularSphereLocalFramedMap4D G w)
    (euc2ProdToEuc4 (sphereLocalCoord4D w,(reflectV0ClosedD2 v).1))).toLinearMap.comp R.toLinearMap) = _
  rw [LinearMap.det_comp,show LinearMap.det R.toLinearMap = -1 from flipCoord4_det _]
  ring

private lemma reflectX0_param (w : SphereS2) (u : Euc 2) :
    reflectX0Euc3CLE (sphereLocalParam4D w u)=
      sphereLocalParam4D (reflectX0SphereS2 w) (reflectV0Euc2CLE u) := by
  have h2 : (reflectX0SphereS2 w).1 2=w.1 2 := rfl
  by_cases hw : 0≤w.1 2
  · ext i;fin_cases i <;> (simp [sphereLocalParam4D,hw,h2,reflectX0Euc3CLE,reflectV0Euc2CLE,
      sphereS2HemispherePlus,stereoDenom];try ring)
  · ext i;fin_cases i <;> (simp [sphereLocalParam4D,hw,h2,reflectX0Euc3CLE,reflectV0Euc2CLE,
      sphereS2HemisphereMinusOriented,sphereS2HemisphereMinus,stereoDenom];try ring)

private lemma reflectX0_coord (w : SphereS2) :
    reflectV0Euc2CLE (sphereLocalCoord4D w)=sphereLocalCoord4D (reflectX0SphereS2 w) := by
  by_cases hw : 0≤w.1 2 <;>
    (ext i;fin_cases i <;> (simp [sphereLocalCoord4D,hw,reflectV0Euc2CLE,reflectX0SphereS2,reflectX0Euc3CLE]; try ring))

lemma step3FrameDet_reverseOrient (w : SphereS2) (v : ClosedD2) :
    step3FrameDet G.reverseOrient w v= -step3FrameDet G (reflectX0SphereS2 w) v := by
  let R := flipCoord4 (0:Fin 4)
  have hpt : R (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))=
      euc2ProdToEuc4 (sphereLocalCoord4D (reflectX0SphereS2 w),v.1) := by
    rw [←reflectX0_coord];ext i;fin_cases i <;> rfl
  have hf : chartAt Euc4 (G.reverseOrient.framing (w,v)) ∘ annularSphereLocalFramedMap4D G.reverseOrient w =
      (chartAt Euc4 (G.framing (reflectX0SphereS2 w,v)) ∘ annularSphereLocalFramedMap4D G (reflectX0SphereS2 w)) ∘ R := by
    funext z
    change chartAt Euc4 (G.framing (reflectX0SphereS2 w,v))
      (G.extMap (reflectX0Euc3CLE (sphereLocalParam4D w (euc4ToEuc2Prod z).1),(euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (G.framing (reflectX0SphereS2 w,v))
      (G.extMap (sphereLocalParam4D (reflectX0SphereS2 w) (euc4ToEuc2Prod (R z)).1,(euc4ToEuc2Prod (R z)).2))
    rw [reflectX0_param]
    rfl
  unfold step3FrameDet
  rw [hf, fderiv_comp _ (hpt.symm ▸ step3Frame_diff G (reflectX0SphereS2 w) v) R.differentiableAt,
    R.hasFDerivAt.fderiv,hpt]
  change LinearMap.det ((fderiv ℝ
    (chartAt Euc4 (G.framing (reflectX0SphereS2 w,v)) ∘ annularSphereLocalFramedMap4D G (reflectX0SphereS2 w))
    (euc2ProdToEuc4 (sphereLocalCoord4D (reflectX0SphereS2 w),v.1))).toLinearMap.comp R.toLinearMap) = _
  rw [LinearMap.det_comp,show LinearMap.det R.toLinearMap = -1 from flipCoord4_det _]
  ring

end Orient

private lemma step3_transverseSign_pm_one
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (α β : Euc 2→M) (x y : Euc 2)
    (hne : manifoldTransverseSign4D orient α β x y≠0) :
    manifoldTransverseSign4D orient α β x y=1 ∨ manifoldTransverseSign4D orient α β x y= -1 := by
  unfold manifoldTransverseSign4D at *
  dsimp only at *
  have hcs := orient.chartSign_eq_pm_one (chartAt Euc4 (α x))
    (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℝ,Euc4)) (n:=∞) (α x)) (α x) (mem_chart_source _ _)
  rcases hcs with hc|hc <;> rw [hc] at hne ⊢ <;>
    unfold transverseSign at hne ⊢ <;> dsimp only at hne ⊢ <;> split_ifs at * <;> norm_num at *

/-- Choose the core crossing sign and the full framing determinant sign
independently, by two exact commuting reflections. In particular no
arbitrary regularity or avoidance assumption is lost in this adjustment. -/
theorem exists_step3_orientAlignedPartner_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (G : AnnularCInfFramedSphere M K)
    (hG : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (w,v)) ∘ annularSphereLocalFramedMap4D G w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (α : Euc 2→M) (a : Euc 2)
    (hpt : α a=G.core southPoleS2)
    (htr : manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D G southPoleS2)
      a (sphereLocalCoord4D southPoleS2)≠0)
    (sign : ℤ) (hsign : sign=1 ∨ sign= -1) (positive : Bool) :
    ∃ (G' : AnnularCInfFramedSphere M K) (flipS flipN : Bool),
      G'=(if flipN then (if flipS then G.reverseOrient else G).reflectNormal else (if flipS then G.reverseOrient else G)) ∧
      Set.range G'.framing=Set.range G.framing ∧ Set.range G'.core=Set.range G.core ∧
      G'.core southPoleS2=G.core southPoleS2 ∧
      (∀ (w : SphereS2) (v : ClosedD2), G'.framing (w,v)=G.framing
        ((if flipS then reflectX0SphereS2 w else w),(if flipN then reflectV0ClosedD2 v else v))) ∧
      (∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G'.framing (w,v)) ∘ annularSphereLocalFramedMap4D G' w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) ∧
      manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D G' southPoleS2)
        a (sphereLocalCoord4D southPoleS2)=sign ∧
      (0 < step3FrameDet G' southPoleS2 ⟨0,mem_closedBall_self zero_le_one⟩ ↔ positive=true) := by
  classical
  let s₀ := manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D G southPoleS2)
    a (sphereLocalCoord4D southPoleS2)
  have hs₀ : s₀=1 ∨ s₀= -1 := step3_transverseSign_pm_one orient _ _ _ _ htr
  let flipS : Bool := decide (s₀≠sign)
  let H := if flipS then G.reverseOrient else G
  have hHframe (w : SphereS2) (v : ClosedD2) : H.framing (w,v)=G.framing (if flipS then reflectX0SphereS2 w else w,v) := by
    by_cases hf : flipS=true <;> simp [H,hf,AnnularCInfFramedSphere.reverseOrient]
  have hHcore : H.core southPoleS2=G.core southPoleS2 := by
    change H.framing (southPoleS2,⟨0,mem_closedBall_self zero_le_one⟩)=_
    rw [hHframe];simp [step3_reflectX0_south,FramedImmersedSphere.core]
  have hHfrange : Set.range H.framing=Set.range G.framing := by
    by_cases hf : flipS=true <;> simp [H,hf,G.reverseOrient_range_framing]
  have hHcrange : Set.range H.core=Set.range G.core := by
    by_cases hf : flipS=true <;> simp [H,hf,G.reverseOrient_range_core]
  have hHbij : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (H.framing (w,v)) ∘ annularSphereLocalFramedMap4D H w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))) := by
    by_cases hf : flipS=true <;> simp only [H,hf,if_true,if_false]
    · exact G.reverseOrient_bijective_fderiv hG
    · exact hG
  have hHs : manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D H southPoleS2)
      a (sphereLocalCoord4D southPoleS2)=sign := by
    by_cases he : s₀=sign
    · have hf : flipS=false := by simp [flipS,he]
      simpa [H,hf,s₀] using he
    · have hf : flipS=true := by simp [flipS,he]
      rw [show H=G.reverseOrient from by simp [H,hf],
        manifoldTransverseSign4D_annular_reverseOrient_right orient G southPoleS2
          (by rw [G.reverseOrient_core,step3_reflectX0_south];exact hpt),step3_reflectX0_south]
      change -s₀=sign
      rcases hs₀ with hs₀|hs₀ <;> rcases hsign with hs|hs <;> rw [hs₀,hs] at he ⊢ <;> norm_num at *
  let v₀ : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let d := step3FrameDet H southPoleS2 v₀
  have hd : d≠0 := (det_ne_zero_iff_injective _).2 ((hHbij southPoleS2 v₀).1)
  let flipN : Bool := decide ((0<d) ≠ (positive=true))
  let G' := if flipN then H.reflectNormal else H
  have hG'frame (w : SphereS2) (v : ClosedD2) : G'.framing (w,v)=
      G.framing ((if flipS then reflectX0SphereS2 w else w),(if flipN then reflectV0ClosedD2 v else v)) := by
    by_cases hf : flipN=true
    · rw [show G'=H.reflectNormal from by simp [G',hf],H.reflectNormal_framing,hHframe]
      simp [hf]
    · rw [show G'=H from by simp [G',hf],hHframe]
      simp [hf]
  have hG'core : G'.core=H.core := by
    by_cases hf : flipN=true <;> simp [G',hf,H.reflectNormal_core]
  have hG'frange : Set.range G'.framing=Set.range H.framing := by
    by_cases hf : flipN=true <;> simp [G',hf,H.reflectNormal_range_framing]
  have hG'bij : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G'.framing (w,v)) ∘ annularSphereLocalFramedMap4D G' w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))) := by
    by_cases hf : flipN=true <;> simp only [G',hf,if_true,if_false]
    · exact H.reflectNormal_bijective_fderiv hHbij
    · exact hHbij
  refine ⟨G',flipS,flipN,rfl,hG'frange.trans hHfrange,by rw [hG'core,hHcrange],
    by rw [hG'core,hHcore],hG'frame,hG'bij,?_,?_⟩
  · by_cases hf : flipN=true
    · rw [show G'=H.reflectNormal from by simp [G',hf],H.reflectNormal_coreMap];exact hHs
    · rw [show G'=H from by simp [G',hf]];exact hHs
  · have hv₀ : reflectV0ClosedD2 v₀=v₀ := Subtype.ext reflectV0Euc2CLE_zero
    change 0<step3FrameDet G' southPoleS2 v₀ ↔ positive=true
    by_cases hf : flipN=true
    · rw [show G'=H.reflectNormal from by simp [G',hf],step3FrameDet_reflectNormal,hv₀]
      change 0< -d ↔ positive=true
      have hne : (0<d) ≠ (positive=true) := of_decide_eq_true hf
      have hniff : ¬ (0<d ↔ positive=true) := fun he => hne (propext he)
      cases positive
      · have hp : 0<d := by by_contra hn; exact hniff (by simp [hn])
        simp [show ¬0< -d by linarith]
      · have hn : ¬0<d := by intro hp;exact hniff (by simp [hp])
        have hneg : d<0 := lt_of_le_of_ne (le_of_not_gt hn) hd
        simp [show 0< -d by linarith]
    · rw [show G'=H from by simp [G',hf]]
      change 0<d ↔ positive=true
      have he : (0<d)=(positive=true) := by
        by_contra hne
        exact hf (decide_eq_true hne)
      exact Iff.of_eq he

#print axioms step3FrameDet_reflectNormal
#print axioms step3FrameDet_reverseOrient
#print axioms exists_step3_orientAlignedPartner_4d
end Poincare4DModern.Outer
