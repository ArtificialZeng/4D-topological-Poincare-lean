import ReverseClaspNormalCoordinates
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalDerivativeComparison

/-! Local singular homology of the ACTUAL recovered normal parameter.
The differential comparison theorem is applied to a constructed geometric
map, not taken as an input. No conclusion about ZeroFraming is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Poincare4D.ReverseClasp
open Set Metric Topology ContinuousMap Filter
open IndependentSignedClasp ClaspSpanning ClaspHomology
open DifferentialGeometry.Topology

def slopeA (k : Fin 4) : ℝ := (corePoint k:ℂ).re*(1+3*(root k)^2/200)
def slopeB (negative : Bool) (k : Fin 4) : ℝ :=
  signedUnit negative*(phaseShift k*rhoD (root k) 0-root k/100)

def diagonal (a b : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((a • Complex.reCLM).prod (b • Complex.imCLM))

theorem diagonal_apply (a b : ℝ) (z : ℂ) : diagonal a b z=⟨a*z.re,b*z.im⟩ := rfl

theorem slopeA_ne_zero (k : Fin 4) : slopeA k≠0 := by
  have h : 0<1+3*(root k)^2/200 := by nlinarith [sq_nonneg (root k)]
  apply mul_ne_zero _ h.ne'
  fin_cases k <;> norm_num [corePoint]

theorem slopeB_ne_zero (negative : Bool) (k : Fin 4) : slopeB negative k≠0 := by
  have hr : 0<rhoD (root k) 0 := by dsimp [rhoD]; nlinarith [sq_nonneg (root k)]
  have hs := root_tight_bounds k
  apply mul_ne_zero (by cases negative <;> norm_num [signedUnit])
  fin_cases k
  all_goals norm_num [phaseShift,corePoint,level] at hs hr ⊢
  all_goals linarith [hs.1,hs.2]

def diagonalEquiv (a b : ℝ) (ha : a≠0) (hb : b≠0) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse' (diagonal a b) (diagonal a⁻¹ b⁻¹)
    (by ext z; simp [diagonal_apply,ha,hb])
    (by ext z; simp [diagonal_apply,ha,hb])

def normalDerivative (negative : Bool) (k : Fin 4) : ℂ ≃L[ℝ] ℂ :=
  diagonalEquiv (slopeA k) (slopeB negative k) (slopeA_ne_zero k) (slopeB_ne_zero negative k)

theorem normalDerivative_apply (negative : Bool) (k : Fin 4) (z : ℂ) :
    normalDerivative negative k z=⟨slopeA k*z.re,slopeB negative k*z.im⟩ := rfl

/-- Full real Frechet derivative of the recovered reflected-disk parameter,
not merely a column or a numerical determinant. -/
theorem normalCoordinate_hasFDerivAt (negative : Bool) (k : Fin 4) :
    HasFDerivAt (normalCoordinate negative k) (normalDerivative negative k : ℂ →L[ℝ] ℂ)
      (root k:ℂ) := by
  have hs : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM (root k:ℂ) := Complex.reCLM.hasFDerivAt
  have ht : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM (root k:ℂ) := Complex.imCLM.hasFDerivAt
  have hr := (((hs.pow 2).sub (ht.pow 2)).mul_const (200:ℝ)⁻¹).const_add 1
  have hx := (hr.mul hs).add_const (phaseShift k)
  have hy := hr.mul ht
  have hsq := (hx.pow 2).add (hy.pow 2)
  have hv : (xD (root k) 0+phaseShift k)^2+(yD (root k) 0)^2=1 := by
    rw [xD_root]
    fin_cases k <;> norm_num [phaseShift,corePoint,level,yD]
  have hnorm := (hsq.sqrt (by change (xD (root k) 0+phaseShift k)^2+(yD (root k) 0)^2≠0; rw [hv]; norm_num)).sub_const 1
  have him := ((hy.const_mul (phaseShift k)).sub ((hs.mul ht).mul_const (100:ℝ)⁻¹)).const_mul (signedUnit negative)
  have hall := Complex.equivRealProdCLM.symm.hasFDerivAt.comp (root k:ℂ) (hnorm.prodMk him)
  convert hall using 1
  · funext z
    apply Complex.ext
    · simp [normalCoordinate,liftBase,Complex.norm_def,Complex.normSq_apply,xD,yD,rhoD,pow_two,div_eq_mul_inv]
    · rfl
  · apply ContinuousLinearMap.ext
    intro z
    apply Complex.ext
    · simp only [normalDerivative_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
        ContinuousLinearEquiv.coe_coe,Complex.equivRealProdCLM_symm_apply_re,
        _root_.sub_apply,_root_.smul_apply,_root_.add_apply,
        Complex.reCLM_apply,Complex.imCLM_apply,
        Complex.ofReal_re,Complex.ofReal_im,smul_eq_mul]
      dsimp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Complex.ofReal_re,Complex.ofReal_im]
      simp only [nsmul_eq_mul,Nat.cast_ofNat]
      have hv' : ((1+((root k)^2-(0:ℝ)^2)/200)*root k+phaseShift k)^2+
          ((1+((root k)^2-(0:ℝ)^2)/200)*0)^2=1 := hv
      simp only [div_eq_mul_inv] at hv'
      rw [hv']
      norm_num only [Real.sqrt_one,zero_pow,sub_zero,mul_zero,zero_mul,add_zero,zero_add,pow_one,Nat.cast_ofNat]
      have hx0 : (1+(root k)^2/200)*root k+phaseShift k=(corePoint k:ℂ).re := by
        have h := xD_root k
        dsimp [xD,rhoD] at h
        dsimp [phaseShift]
        linarith
      dsimp [slopeA]
      rw [←hx0]
      ring
    · simp [normalDerivative,diagonalEquiv,diagonal_apply,slopeB,rhoD]
      ring

theorem diagonal_det (a b : ℝ) : LinearMap.det (diagonal a b).toLinearMap=a*b := by
  rw [←LinearMap.det_toMatrix Complex.basisOneI]
  have hm : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (diagonal a b).toLinearMap=
      !![a,0;0,b] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,diagonal_apply]
  simp [hm,Matrix.det_fin_two]

theorem normalDerivative_det (negative : Bool) (k : Fin 4) :
    LinearMap.det (normalDerivative negative k).toLinearMap=slopeA k*slopeB negative k :=
  diagonal_det _ _

def localSign (negative : Bool) (k : Fin 4) : ℤ :=
  if k.val<2 then (if negative then 1 else -1) else (if negative then -1 else 1)

theorem sign_slopeA (k : Fin 4) : SignType.sign (slopeA k)=![1,-1,1,-1] k := by
  have h : 0<1+3*(root k)^2/200 := by nlinarith [sq_nonneg (root k)]
  fin_cases k
  all_goals norm_num [slopeA,corePoint] at h ⊢
  all_goals first | exact sign_pos h | exact sign_neg (by linarith)

theorem sign_baseB (k : Fin 4) :
    SignType.sign (phaseShift k*rhoD (root k) 0-root k/100)=![-1,1,1,-1] k := by
  have hr : 0<rhoD (root k) 0 := by dsimp [rhoD]; nlinarith [sq_nonneg (root k)]
  have hs := root_tight_bounds k
  fin_cases k
  all_goals norm_num [phaseShift,corePoint,level] at hs hr ⊢
  all_goals first | exact sign_pos (by linarith [hs.1,hs.2]) | exact sign_neg (by linarith [hs.1,hs.2])

theorem normalDerivative_sign (negative : Bool) (k : Fin 4) :
    (SignType.sign (LinearMap.det (normalDerivative negative k).toLinearMap):ℤ)=localSign negative k := by
  rw [normalDerivative_det,sign_mul,sign_slopeA]
  simp only [slopeB,sign_mul,sign_baseB]
  cases negative <;> fin_cases k <;> norm_num [localSign,signedUnit]

def centeredNormal (negative : Bool) (k : Fin 4) : C(ℂ,ℂ) :=
  ⟨fun z => normalCoordinate negative k ((root k:ℂ)+z),
    (normalCoordinate_continuous negative k).comp (continuous_const.add continuous_id)⟩

theorem centeredNormal_zero (negative : Bool) (k : Fin 4) : centeredNormal negative k 0=0 := by
  change normalCoordinate negative k ((root k:ℂ)+0)=0
  rw [add_zero,normalCoordinate_center]

theorem centeredNormal_derivative (negative : Bool) (k : Fin 4) :
    HasFDerivAt (centeredNormal negative k) (normalDerivative negative k : ℂ →L[ℝ] ℂ) 0 := by
  have hg : HasFDerivAt (fun z : ℂ => (root k:ℂ)+z) (ContinuousLinearMap.id ℝ ℂ) (0:ℂ) :=
    (hasFDerivAt_id (0:ℂ)).const_add (root k:ℂ)
  have hf : HasFDerivAt (normalCoordinate negative k) (normalDerivative negative k : ℂ →L[ℝ] ℂ)
      ((root k:ℂ)+(0:ℂ)) := by
    simpa only [add_zero] using normalCoordinate_hasFDerivAt negative k
  simpa only [ContinuousLinearMap.comp_id,centeredNormal,ContinuousMap.coe_mk,Function.comp_def] using hf.comp (0:ℂ) hg

/-- A genuine local singular-H2 computation for the ACTUAL normal parameter.
The ball is inside the explicit geometric domain where reverseDisk_in_tube
and the exact normal-zero theorem apply. No local homology formula is a premise.
The assembly argument follows the native LocalDerivativeComparison proof,
specialized here to the actual map and dimension two. -/
theorem actual_normal_local_homology (negative : Bool) (k : Fin 4) :
    ∃ (r : ℝ) (hr : 0<r),
      (∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain negative k) ∧
      ∃ h : C(ball (0:ℂ) r,ℂ),
        (∀ z, h z=normalCoordinate negative k ((root k:ℂ)+(z:ℂ))) ∧
        ∃ hp : MapsTo h
          ({(⟨0,mem_ball_self hr⟩ : ball (0:ℂ) r)}ᶜ : Set _) ({0}ᶜ : Set ℂ),
          (integralRelativeHomologyMap 2 h hp).comp
            (integralLocalHomologyNeighborhoodIso 2 (0:ℂ) (ball (0:ℂ) r)
              isOpen_ball (mem_ball_self hr)).inv.hom =
                localSign negative k • LinearMap.id := by
  let s : Set ℂ := (fun z : ℂ => (root k:ℂ)+z) ⁻¹' normalDomain negative k
  have hs : s∈𝓝 (0:ℂ) :=
    ((normalDomain_open negative k).preimage (continuous_const.add continuous_id)).mem_nhds
      (by change (root k:ℂ)+(0:ℂ)∈normalDomain negative k
          simpa only [add_zero] using normalDomain_center negative k)
  obtain ⟨r,hr,hrs,g,h,hg,hh,hgp,hhp,hcompare⟩ :=
    exists_ball_relative_homologyMap_eq_derivative (normalDerivative negative k)
      (centeredNormal_zero negative k) (centeredNormal_derivative negative k) hs
      (centeredNormal negative k).continuous.continuousOn
  let U : Set ℂ := ball (0:ℂ) r
  let J := integralLocalHomologyNeighborhoodIso 2 (0:ℂ) U isOpen_ball (mem_ball_self hr)
  let L := toContinuousMap (normalDerivative negative k)
  have hL : MapsTo L ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) :=
    fun _ hx he => hx ((normalDerivative negative k).injective (he.trans (map_zero _).symm))
  have hinc : L.comp (singularSubspaceInclusion U)=g := by
    apply ContinuousMap.ext
    intro z
    exact (hg z).symm
  have hJmap : J.hom.hom=integralRelativeHomologyMap 2 (singularSubspaceInclusion U)
      (neighborhoodPointComplement_mapsTo (0:ℂ) U (mem_ball_self hr)) :=
    integralLocalHomologyNeighborhoodIso_hom 2 (0:ℂ) U isOpen_ball (mem_ball_self hr)
  have hgmap : integralRelativeHomologyMap 2 g hgp=
      (integralRelativeHomologyMap 2 L hL).comp J.hom.hom := by
    rw [hJmap,←integralRelativeHomologyMap_comp]
    simp only [hinc]
  have hcancel : J.hom.hom.comp J.inv.hom=LinearMap.id :=
    congrArg (fun f => f.hom) J.inv_hom_id
  refine ⟨r,hr,(fun z => hrs z.property),h,hh,hhp,?_⟩
  change (integralRelativeHomologyMap 2 h hhp).comp J.inv.hom=_
  rw [hcompare 1,hgmap,LinearMap.comp_assoc,hcancel,LinearMap.comp_id]
  have he := integralRelativeHomologyMap_linearEquiv_eq_det_sign (normalDerivative negative k)
  rw [normalDerivative_sign] at he
  have hdim : Module.finrank ℝ ℂ=2 := Complex.finrank_real_complex
  change integralRelativeHomologyMap (Module.finrank ℝ ℂ) L hL=localSign negative k • LinearMap.id at he
  rw [hdim] at he
  exact he

end Poincare4D.ReverseClasp
