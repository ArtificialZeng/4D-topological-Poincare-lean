import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeModel5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckDropV2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Regularity of the Euclidean source neck

The framed profile of the explicit neck has nonsingular differential on the
zero section, because its second coordinate direction is the unit normal to
the regular profile curve. A compactness argument gives a uniform tubular
radius on the compact neck.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

private def neckProfileSpeed (s : ℝ) : ℝ :=
  Real.sqrt ((32*s)^2 + (deriv neckH s)^2)

private def neckProfileNR (s : ℝ) : ℝ := -(deriv neckH s) / neckProfileSpeed s
private def neckProfileNH (s : ℝ) : ℝ := (32*s) / neckProfileSpeed s

private lemma neckProfileSpeed_pos (s : ℝ) : 0 < neckProfileSpeed s :=
  Real.sqrt_pos.mpr (neckProfile_speed_pos s)

private lemma neckProfileSpeed_cd : ContDiff ℝ ∞ neckProfileSpeed := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => (32*s)^2 + (deriv neckH s)^2) :=
    ((contDiff_const.mul contDiff_id).pow 2).add (contDiff_neckH.deriv'.pow 2)
  exact h.sqrt (fun s => (neckProfile_speed_pos s).ne')

private lemma neckProfileNR_cd : ContDiff ℝ ∞ neckProfileNR :=
  contDiff_neckH.deriv'.neg.div neckProfileSpeed_cd (fun s => (neckProfileSpeed_pos s).ne')

private lemma neckProfileNH_cd : ContDiff ℝ ∞ neckProfileNH :=
  (contDiff_const.mul contDiff_id).div neckProfileSpeed_cd (fun s => (neckProfileSpeed_pos s).ne')

/-- Planar normal thickening of the neck profile. The normal coordinate is
an actual length, not a rescaled closed-disc coordinate. -/
def neckFramedProfile (p : ℝ × ℝ) : ℝ × ℝ :=
  (neckR p.1 + p.2 * neckProfileNR p.1,
   neckH p.1 + p.2 * neckProfileNH p.1)

lemma contDiff_neckFramedProfile : ContDiff ℝ ∞ neckFramedProfile :=
  ((contDiff_neckR.comp contDiff_fst).add (contDiff_snd.mul (neckProfileNR_cd.comp contDiff_fst))).prodMk
    ((contDiff_neckH.comp contDiff_fst).add (contDiff_snd.mul (neckProfileNH_cd.comp contDiff_fst)))

private lemma neckR_hasDerivAt (s : ℝ) : HasDerivAt neckR (32*s) s := by
  have h := (hasDerivAt_const s (3/4:ℝ)).add
    (((hasDerivAt_id s).pow 2).const_mul 16)
  convert h using 1
  · rfl
  · norm_num
    <;> ring

/-- The planar framed profile has an invertible derivative everywhere on its
zero section. -/
theorem neckFramedProfile_bijective_fderiv_zero (s : ℝ) :
    Function.Bijective (fderiv ℝ neckFramedProfile (s,0)) := by
  let A := fderiv ℝ neckFramedProfile (s,0)
  have hdR := (neckR_hasDerivAt s).hasFDerivAt.comp (s, (0:ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (s,(0:ℝ))))
  have hdH := ((contDiff_neckH.differentiable (by simp) s).hasDerivAt).hasFDerivAt.comp
    (s,(0:ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (s,(0:ℝ))))
  have hdNR := (neckProfileNR_cd.differentiable (by simp) s).hasFDerivAt.comp
    (s,(0:ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (s,(0:ℝ))))
  have hdNH := (neckProfileNH_cd.differentiable (by simp) s).hasFDerivAt.comp
    (s,(0:ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (s,(0:ℝ))))
  have hd₀ := hdR.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s,(0:ℝ)))).mul hdNR)
  have hd₁ := hdH.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s,(0:ℝ)))).mul hdNH)
  have hd := hd₀.prodMk hd₁
  have hcalc (a : ℝ × ℝ) : A a =
      (32*s*a.1 + neckProfileNR s*a.2, deriv neckH s*a.1 + neckProfileNH s*a.2) := by
    change fderiv ℝ neckFramedProfile (s,0) a = _
    have hd' : HasFDerivAt neckFramedProfile _ (s,0) := hd
    rw [hd'.fderiv]
    simp [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).2
    intro a ha
    have h₀ := congrArg Prod.fst ((hcalc a).symm.trans ha)
    have h₁ := congrArg Prod.snd ((hcalc a).symm.trans ha)
    simp only [Prod.fst_zero, Prod.snd_zero] at h₀ h₁
    have hsp : neckProfileSpeed s ≠ 0 := (neckProfileSpeed_pos s).ne'
    have hspeed : (32*s)^2 + (deriv neckH s)^2 ≠ 0 := (neckProfile_speed_pos s).ne'
    change 32*s*a.1 + (-(deriv neckH s) / neckProfileSpeed s)*a.2 = 0 at h₀
    change deriv neckH s*a.1 + ((32*s) / neckProfileSpeed s)*a.2 = 0 at h₁
    have he₀ := congrArg (fun x : ℝ => neckProfileSpeed s*x) h₀
    have he₁ := congrArg (fun x : ℝ => neckProfileSpeed s*x) h₁
    field_simp [hsp] at he₀ he₁
    have hlin₀ : neckProfileSpeed s * ((32*s)^2 + (deriv neckH s)^2) * a.1 = 0 := by
      linear_combination (32*s)*he₀ + (deriv neckH s)*he₁
    have hlin₁ : ((32*s)^2 + (deriv neckH s)^2) * a.2 = 0 := by
      linear_combination -(deriv neckH s)*he₀ + (32*s)*he₁
    exact Prod.ext ((mul_eq_zero.mp hlin₀).resolve_left (mul_ne_zero hsp hspeed))
      ((mul_eq_zero.mp hlin₁).resolve_left hspeed)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

/-- On any compact latitude interval there is a single positive width on
which the profile radius remains positive and its derivative invertible. -/
theorem exists_neckFramedProfile_regular_width {a b : ℝ} :
    ∃ η > (0:ℝ), ∀ s ∈ Icc a b, ∀ n : ℝ, |n| < η →
      0 < (neckFramedProfile (s,n)).1 ∧
        Function.Bijective (fderiv ℝ neckFramedProfile (s,n)) := by
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ {(0:ℝ)}
  let U : Set (ℝ × ℝ) := {x | 0 < (neckFramedProfile x).1 ∧
    (fderiv ℝ neckFramedProfile x).det ≠ 0}
  have hU : IsOpen U := by
    have hd : Continuous (fun x => (fderiv ℝ neckFramedProfile x).det) :=
      ContinuousLinearMap.continuous_det.comp (contDiff_neckFramedProfile.continuous_fderiv (by simp))
    exact (isOpen_lt continuous_const (contDiff_neckFramedProfile.continuous.fst)).inter
      (isOpen_ne.preimage hd)
  have hKU : K ⊆ U := by
    intro x hx
    have hx0 : x.2 = 0 := hx.2
    rcases x with ⟨s,n⟩
    change n = 0 at hx0
    subst n
    refine ⟨?_, ?_⟩
    · change 0 < neckR s + 0 * neckProfileNR s
      nlinarith [neckR_ge s]
    · intro hd
      exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
        (LinearMap.ker_eq_bot.mpr (neckFramedProfile_bijective_fderiv_zero s).injective)
  obtain ⟨η, hη, hsub⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open hU hKU
  refine ⟨η, hη, ?_⟩
  intro s hs n hn
  have hmem : (s,n) ∈ thickening η K := by
    rw [mem_thickening_iff]
    refine ⟨(s,0), ⟨hs,rfl⟩, ?_⟩
    simpa [Prod.dist_eq, Real.dist_eq] using hn
  obtain ⟨hr, hd⟩ := hsub hmem
  have hker : LinearMap.ker (fderiv ℝ neckFramedProfile (s,n)).toLinearMap = ⊥ := by
    by_contra hn
    exact hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  have hi : Function.Injective (fderiv ℝ neckFramedProfile (s,n)) := LinearMap.ker_eq_bot.mp hker
  exact ⟨hr, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

#print axioms neckFramedProfile_bijective_fderiv_zero
#print axioms exists_neckFramedProfile_regular_width

private lemma neckSphereSq (w : Euc 3) (hw : w ∈ SphereS2) :
    w 0 ^ 2 + w 1 ^ 2 = 1 - w 2 ^ 2 := by
  have h := congrArg (fun x : ℝ => x ^ 2) (mem_sphere_zero_iff_norm.mp hw)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
  linarith

private def neckOutputRadius (y : Euc4) : ℝ := Real.sqrt (y 0^2+y 1^2)
private def neckOutputProfile (y : Euc4) : ℝ × ℝ := (neckOutputRadius y, y 3)

private lemma neckModelMapZ_coords
    (c ε : ℝ) (w : Euc 3) (v : Euc 2) :
    let s := 2*(w 2-c)
    let P := neckFramedProfile (s,ε*v 1)
    let ρ := Real.sqrt (w 0^2+w 1^2)
    let y := neckModelMapZ c ε (w,v)
    y 0 = P.1*(w 0/ρ) ∧ y 1 = P.1*(w 1/ρ) ∧ y 2 = ε*v 0 ∧ y 3 = P.2 := by
  intro s P ρ y
  exact ⟨rfl,rfl,rfl,rfl⟩

private lemma neckModelMapZ_outputProfile
    {c ε : ℝ} {w : Euc 3} {v : Euc 2}
    (hρ : 0 < w 0^2+w 1^2) (hP : 0 < (neckFramedProfile (2*(w 2-c),ε*v 1)).1) :
    neckOutputProfile (neckModelMapZ c ε (w,v)) = neckFramedProfile (2*(w 2-c),ε*v 1) := by
  let y := neckModelMapZ c ε (w,v)
  let P := neckFramedProfile (2*(w 2-c),ε*v 1)
  let ρ := Real.sqrt (w 0^2+w 1^2)
  obtain ⟨h0,h1,h2,h3⟩ := neckModelMapZ_coords c ε w v
  have hρne : ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hρsq : ρ^2 = w 0^2+w 1^2 := Real.sq_sqrt hρ.le
  have hsum : y 0^2+y 1^2=P.1^2 := by
    change y 0 = P.1*(w 0/ρ) at h0
    change y 1 = P.1*(w 1/ρ) at h1
    rw [h0,h1]
    field_simp [hρne]
    rw [hρsq]
  apply Prod.ext
  · change Real.sqrt (y 0^2+y 1^2)=P.1
    rw [hsum, Real.sqrt_sq hP.le]
  · exact h3

private lemma neckOutputRadius_cd {y : Euc4} (hy : 0 < neckOutputRadius y) :
    ContDiffAt ℝ ∞ neckOutputRadius y := by
  have hp : 0 < y 0^2+y 1^2 := Real.sqrt_pos.mp hy
  have h0 : ContDiffAt ℝ ∞ (fun y : Euc4 => y 0) y := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun y : Euc4 => y 1) y := (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 4)).contDiff.contDiffAt
  exact ((h0.pow 2).add (h1.pow 2)).sqrt hp.ne'

private def neckRecoverLatitude (c : ℝ) (a : (ℝ × ℝ) × Euc4) : ℝ := c+a.1.1/2

private def neckRecoverSphere (c : ℝ) (a : (ℝ × ℝ) × Euc4) : Euc 3 :=
  let t := neckRecoverLatitude c a
  let r := Real.sqrt (1-t^2)
  WithLp.toLp 2 ![r * (a.2 0 / neckOutputRadius a.2),
    r * (a.2 1 / neckOutputRadius a.2),t]

private lemma neckRecoverSphere_cd {c : ℝ} {a : (ℝ × ℝ) × Euc4}
    (hLat : |neckRecoverLatitude c a| < 1) (hRad : 0 < neckOutputRadius a.2) :
    ContDiffAt ℝ ∞ (neckRecoverSphere c) a := by
  have hlat : ContDiffAt ℝ ∞ (neckRecoverLatitude c) a :=
    contDiffAt_const.add ((contDiffAt_fst.fst).div_const 2)
  have harg : 0 < 1-(neckRecoverLatitude c a)^2 := by
    have hb := abs_lt.mp hLat
    nlinarith [mul_pos (show 0 < 1-neckRecoverLatitude c a by linarith)
      (show 0 < 1+neckRecoverLatitude c a by linarith)]
  have hs := (contDiffAt_const.sub (hlat.pow 2)).sqrt harg.ne'
  have hrad := (neckOutputRadius_cd hRad).comp a contDiffAt_snd
  have hco (i : Fin 4) : ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × Euc4 => a.2 i) a :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp a contDiffAt_snd
  have hpi : ContDiffAt ℝ ∞ (fun x : (ℝ × ℝ) × Euc4 =>
      ![Real.sqrt (1-(neckRecoverLatitude c x)^2) * (x.2 0 / neckOutputRadius x.2),
        Real.sqrt (1-(neckRecoverLatitude c x)^2) * (x.2 1 / neckOutputRadius x.2),
        neckRecoverLatitude c x]) a :=
    contDiffAt_pi.mpr (fun i => match i with
      | 0 => hs.mul ((hco 0).div hrad hRad.ne')
      | 1 => hs.mul ((hco 1).div hrad hRad.ne')
      | 2 => hlat)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp a hpi

private lemma neckRecoverSphere_match {c ε : ℝ} {w : Euc 3} {v : Euc 2}
    (hw : w ∈ SphereS2) (hLat : |w 2| < 1)
    (hP : 0 < (neckFramedProfile (2*(w 2-c),ε*v 1)).1) :
    neckRecoverSphere c ((2*(w 2-c),ε*v 1),neckModelMapZ c ε (w,v)) = w := by
  let y := neckModelMapZ c ε (w,v)
  let a : (ℝ × ℝ) × Euc4 := ((2*(w 2-c),ε*v 1),y)
  let ρ := Real.sqrt (w 0^2+w 1^2)
  let P := neckFramedProfile (2*(w 2-c),ε*v 1)
  have hlat : neckRecoverLatitude c a = w 2 := by
    unfold neckRecoverLatitude a; ring
  have hρ : 0 < w 0^2+w 1^2 := by
    rw [neckSphereSq w hw]
    have hb := abs_lt.mp hLat
    nlinarith [mul_pos (show 0 < 1-w 2 by linarith) (show 0 < 1+w 2 by linarith)]
  have hρne : ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hrad : neckOutputRadius y = P.1 := congrArg Prod.fst (neckModelMapZ_outputProfile hρ hP)
  obtain ⟨h0,h1,_,_⟩ := neckModelMapZ_coords c ε w v
  change neckRecoverSphere c a = w
  have hsq : Real.sqrt (1-(w 2)^2)=ρ := by
    unfold ρ; rw [neckSphereSq w hw]
  unfold neckRecoverSphere
  dsimp only
  rw [hlat, hsq]
  change WithLp.toLp 2 ![ρ*(y 0/neckOutputRadius y),ρ*(y 1/neckOutputRadius y),w 2]=w
  rw [hrad]
  have hPne : P.1 ≠ 0 := hP.ne'
  ext i; fin_cases i
  · change ρ*(y 0/P.1)=w 0
    change y 0=P.1*(w 0/ρ) at h0
    rw [h0]; field_simp [hρne,hPne]
  · change ρ*(y 1/P.1)=w 1
    change y 1=P.1*(w 1/ρ) at h1
    rw [h1]; field_simp [hρne,hPne]
  · rfl

private def neckRegularityProdCLE : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun a b => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
     map_smul' := fun k a => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
    Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv

private def neckRecoverCoordinates (w : SphereS2) (c ε : ℝ)
    (a : (ℝ × ℝ) × Euc4) : Euc4 :=
  euc2ProdToEuc4 (sphereLocalInv4D w (neckRecoverSphere c a),
    Core.mkEuc2 (a.2 2/ε) (a.1.2/ε))

/-- Wherever the framed planar profile is regular with positive radius, the
full four-dimensional source neck is regular in the stereographic charts. -/
theorem neckModelMapZ_bijective_fderiv_of_profile
    {c ε : ℝ} (hε : 0 < ε) (w : SphereS2) (v : Euc 2)
    (hw : |w.1 2| < 1)
    (hP : 0 < (neckFramedProfile (2*(w.1 2-c),ε*v 1)).1)
    (hPbij : Function.Bijective (fderiv ℝ neckFramedProfile (2*(w.1 2-c),ε*v 1))) :
    Function.Bijective (fderiv ℝ (fun z : Euc4 =>
      neckModelMapZ c ε (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
      (euc2ProdToEuc4 (sphereLocalCoord4D w,v))) := by
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D w,v)
  let W : Euc4 → Euc 3 := fun z => sphereLocalParam4D w (euc4ToEuc2Prod z).1
  let V : Euc4 → Euc 2 := fun z => (euc4ToEuc2Prod z).2
  let X : Euc4 → ℝ × ℝ := fun z => (2*(W z 2-c),ε*V z 1)
  let F : Euc4 → Euc4 := fun z => neckModelMapZ c ε (W z,V z)
  let Z : Euc4 → (ℝ × ℝ) × Euc4 := fun z => (X z,F z)
  have hW₀ : W z₀=w.1 := by simp [W,z₀,sphereLocalParam4D_apply_coord]
  have hV₀ : V z₀=v := by simp [V,z₀]
  have hX₀ : X z₀=(2*(w.1 2-c),ε*v 1) := by simp [X,hW₀,hV₀]
  have hWcd : ContDiff ℝ ∞ W := (contDiff_sphereLocalParam4D w).comp neckRegularityProdCLE.contDiff.fst
  have hVcd : ContDiff ℝ ∞ V := neckRegularityProdCLE.contDiff.snd
  have hXcd : ContDiff ℝ ∞ X :=
    (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).contDiff.comp hWcd).sub contDiff_const)).prodMk
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).contDiff.comp hVcd))
  have hwρ : 0 < w.1 0^2+w.1 1^2 := by
    rw [neckSphereSq w.1 w.2]
    have hb := abs_lt.mp hw
    nlinarith [mul_pos (show 0 < 1-w.1 2 by linarith) (show 0 < 1+w.1 2 by linarith)]
  have hFcd : ContDiffAt ℝ ∞ F z₀ :=
    ContDiffAt.comp (g := neckModelMapZ c ε) (f := fun z => (W z,V z)) z₀
      (contDiffAt_neckModelMapZ c ε (p := (W z₀,V z₀)) (by change 0 < W z₀ 0^2+W z₀ 1^2; rw [hW₀];exact hwρ))
      (hWcd.contDiffAt.prodMk hVcd.contDiffAt)
  have hPev : ∀ᶠ z in 𝓝 z₀, 0 < (neckFramedProfile (X z)).1 :=
    ((contDiff_neckFramedProfile.continuous.comp hXcd.continuous).fst.continuousAt.eventually
      (Ioi_mem_nhds (show 0 < (neckFramedProfile (X z₀)).1 by rwa [hX₀])))
  have hWev : ∀ᶠ z in 𝓝 z₀, |W z 2| < 1 := by
    exact ((isOpen_Iio.preimage (((EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).continuous.comp hWcd.continuous).abs)).mem_nhds
      (show |W z₀ 2|<1 by rwa [hW₀]))
  have hRecEv : neckOutputProfile ∘ F =ᶠ[𝓝 z₀] neckFramedProfile ∘ X := by
    filter_upwards [hPev,hWev] with z hp hz
    have hs : W z ∈ SphereS2 := sphereLocalParam4D_mem_sphere w _
    have hρ : 0 < W z 0^2+W z 1^2 := by
      rw [neckSphereSq _ hs]
      have hb := abs_lt.mp hz
      nlinarith [mul_pos (show 0 < 1-W z 2 by linarith) (show 0 < 1+W z 2 by linarith)]
    exact neckModelMapZ_outputProfile hρ hp
  have hR₀ : 0 < neckOutputRadius (F z₀) := by
    have h := congrArg Prod.fst hRecEv.eq_of_nhds
    change neckOutputRadius (F z₀) = (neckFramedProfile (X z₀)).1 at h
    rw [h,hX₀]; exact hP
  have hBd : DifferentiableAt ℝ neckOutputProfile (F z₀) :=
    ((neckOutputRadius_cd hR₀).prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (3:Fin 4)).contDiff.contDiffAt).differentiableAt (by simp)
  have hFdiff := hFcd.differentiableAt (by simp)
  have hXdiff := hXcd.differentiable (by simp) z₀
  have hChain : fderiv ℝ (neckOutputProfile ∘ F) z₀ = fderiv ℝ (neckFramedProfile ∘ X) z₀ :=
    hRecEv.fderiv_eq
  rw [fderiv_comp z₀ hBd hFdiff,
    fderiv_comp z₀ (contDiff_neckFramedProfile.differentiable (by simp) _) hXdiff] at hChain
  have hRmatch : neckRecoverSphere c (Z z₀)=w.1 := by
    have h := neckRecoverSphere_match (c := c) (ε := ε) w.2 hw hP
    simpa [Z,X,F,hW₀,hV₀] using h
  have hRecLat : neckRecoverLatitude c (Z z₀)=w.1 2 := by
    simp [neckRecoverLatitude,Z,hX₀]
  have hRecCD : ContDiffAt ℝ ∞ (neckRecoverSphere c) (Z z₀) :=
    neckRecoverSphere_cd (by rwa [hRecLat]) hR₀
  have hRecW : ContDiffAt ℝ ∞ (sphereLocalInv4D w ∘ neckRecoverSphere c) (Z z₀) := by
    have h : ContDiffAt ℝ ∞ (sphereLocalInv4D w) (neckRecoverSphere c (Z z₀)) := by
      rw [hRmatch]; exact contDiffAt_sphereLocalInv4D w
    exact h.comp (Z z₀) hRecCD
  have hRecV : ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × Euc4 =>
      Core.mkEuc2 (a.2 2/ε) (a.1.2/ε)) (Z z₀) := by
    have h2 : ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × Euc4 => a.2 2) (Z z₀) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 4)).contDiff.contDiffAt.comp (Z z₀) contDiffAt_snd
    have h3 : ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × Euc4 => a.1.2) (Z z₀) := contDiffAt_fst.snd
    have hpi : ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × Euc4 => ![a.2 2/ε,a.1.2/ε]) (Z z₀) :=
      contDiffAt_pi.mpr (fun i => match i with
        | 0 => h2.div_const ε
        | 1 => h3.div_const ε)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp (Z z₀) hpi
  have hRecDiff : DifferentiableAt ℝ (neckRecoverCoordinates w c ε) (Z z₀) :=
    (neckRegularityProdCLE.symm.contDiff.contDiffAt.comp (Z z₀) (hRecW.prodMk hRecV)).differentiableAt (by simp)
  have hRecLeft : neckRecoverCoordinates w c ε ∘ Z =ᶠ[𝓝 z₀] id := by
    filter_upwards [hPev,hWev] with z hp hz
    have hRecS : neckRecoverSphere c (Z z) = W z :=
      neckRecoverSphere_match (sphereLocalParam4D_mem_sphere w _) hz hp
    obtain ⟨_,_,hv, _⟩ := neckModelMapZ_coords c ε (W z) (V z)
    have hRecNv : Core.mkEuc2 (F z 2 / ε) ((X z).2/ε) = V z := by
      ext i; fin_cases i
      · change F z 2/ε = V z 0
        change F z 2=ε*V z 0 at hv
        rw [hv]; field_simp [hε.ne']
      · change ε*V z 1/ε = V z 1
        field_simp [hε.ne']
    change euc2ProdToEuc4 (sphereLocalInv4D w (neckRecoverSphere c (Z z)),
        Core.mkEuc2 (F z 2/ε) ((X z).2/ε)) = z
    rw [hRecS,hRecNv]
    change euc2ProdToEuc4 (sphereLocalInv4D w (sphereLocalParam4D w (euc4ToEuc2Prod z).1),
      (euc4ToEuc2Prod z).2) = z
    rw [sphereLocalInv4D_sphereLocalParam4D_self,euc2ProdToEuc4_euc4ToEuc2Prod]
  have hD := (hRecDiff.hasFDerivAt.comp z₀ (hXdiff.hasFDerivAt.prodMk hFdiff.hasFDerivAt)).fderiv
  change fderiv ℝ (neckRecoverCoordinates w c ε ∘ Z) z₀ = _ at hD
  rw [hRecLeft.fderiv_eq,fderiv_id] at hD
  have hi : Function.Injective (fderiv ℝ F z₀) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro ξ hξ
    have hh := congrArg (fun A : Euc4 →L[ℝ] (ℝ × ℝ) => A ξ) hChain
    simp only [ContinuousLinearMap.comp_apply,hξ,map_zero] at hh
    have hx : fderiv ℝ X z₀ ξ = 0 := by
      apply hPbij.injective
      rw [← hX₀,← hh,map_zero]
    have he := congrArg (fun A : Euc4 →L[ℝ] Euc4 => A ξ) hD
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,hx,hξ] at he
    change ξ = (fderiv ℝ (neckRecoverCoordinates w c ε) (Z z₀)) 0 at he
    simpa using he
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

/-- The same small radius works for both necks on the whole closed disc. -/
theorem exists_neckModelMapZ_regular_width :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧
      ∀ (c : ℝ), (c = 1/2 ∨ c = -1/2) →
      ∀ (p : SphereS2 × ClosedD2), |p.1.1 2-c| ≤ 1/8 →
        Function.Bijective (fderiv ℝ (fun z : Euc4 =>
          neckModelMapZ c ε (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2))
          (euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1))) := by
  obtain ⟨η,hη,hwidth⟩ := exists_neckFramedProfile_regular_width (a := -1/4) (b := 1/4)
  let ε := min (1/4) (η/2)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  refine ⟨ε,hε,min_le_left _ _,? _⟩
  intro c hc p hp
  have hw : |p.1.1 2| < 1 := by
    have hb := abs_le.mp hp
    rcases hc with hc | hc <;> rw [hc] at hb <;> exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hs : 2*(p.1.1 2-c) ∈ Icc (-1/4 : ℝ) (1/4) := by
    have hb := abs_le.mp hp
    exact ⟨by linarith,by linarith⟩
  have hv : |p.2.1 1| ≤ 1 := by
    have h := PiLp.norm_apply_le p.2.1 (1:Fin 2)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mem_closedBall_zero_iff.mp p.2.2)
  have hn : |ε*p.2.1 1| < η := by
    rw [abs_mul,abs_of_pos hε]
    have hle := mul_le_mul_of_nonneg_left hv hε.le
    exact (by simpa using hle : ε*|p.2.1 1| ≤ ε).trans_lt
      ((min_le_right _ _).trans_lt (by linarith))
  obtain ⟨hr,hbij⟩ := hwidth _ hs _ hn
  exact neckModelMapZ_bijective_fderiv_of_profile hε p.1 p.2.1 hw hr hbij

#print axioms neckModelMapZ_bijective_fderiv_of_profile
#print axioms exists_neckModelMapZ_regular_width

/-- The unthickened cylindrical neck is an embedded annulus, without any
smallness assumption on the (unused) normal scale. -/
theorem neckModelMapZ_core_injOn (c ε : ℝ) :
    Set.InjOn (fun w : SphereS2 => neckModelMapZ c ε (w.1,0)) {w | |w.1 2|<1} := by
  intro a ha b hb he
  have hR (w : SphereS2) : 0 < (neckFramedProfile (2*(w.1 2-c),ε*(0:Euc 2) 1)).1 := by
    change 0 < neckR (2*(w.1 2-c)) + ε*0*neckProfileNR _
    nlinarith [neckR_ge (2*(w.1 2-c))]
  have hρ (w : SphereS2) (hw : |w.1 2|<1) : 0 < w.1 0^2+w.1 1^2 := by
    rw [neckSphereSq w.1 w.2]
    have hh := abs_lt.mp hw
    nlinarith [mul_pos (show 0<1-w.1 2 by linarith) (show 0<1+w.1 2 by linarith)]
  have hprof_a := neckModelMapZ_outputProfile (c:=c) (ε:=ε) (v:=0) (hρ a ha) (hR a)
  have hprof_b := neckModelMapZ_outputProfile (c:=c) (ε:=ε) (v:=0) (hρ b hb) (hR b)
  have heq := hprof_a.symm.trans ((congrArg neckOutputProfile he).trans hprof_b)
  have hlat : 2*(a.1 2-c)=2*(b.1 2-c) := by
    apply neckProfile_injective
    simpa [neckFramedProfile,PiLp.zero_apply] using heq
  have hrec_a := neckRecoverSphere_match (c:=c) (ε:=ε) (v:=0) a.2 ha (hR a)
  have hrec_b := neckRecoverSphere_match (c:=c) (ε:=ε) (v:=0) b.2 hb (hR b)
  change neckModelMapZ c ε (a.1,0)=neckModelMapZ c ε (b.1,0) at he
  apply Subtype.ext
  rw [← hrec_a,← hrec_b,hlat,he]

#print axioms neckModelMapZ_core_injOn

end Poincare4DModern.Outer
