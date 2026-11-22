import A9XContactRegular5
import A9XGeometryAssembly5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem stripScaling_inj5 : Function.Injective stripScaling := by
  have hs : Function.Surjective stripScaling := fun x => ⟨unscaleGenerator x,stripScaling_unscaleGenerator x⟩
  exact LinearMap.injective_iff_surjective.mpr hs

theorem inwardTorus_raw_coordinates {Q : LevelTree} (a : PortIndex Q 1) (r : ℝ)
    (hr : 0 < r ∧ r < 1) (p : S1 × S1) :
    coreRawRead a (A9A.inwardTorus Q r hr a p).val =
      ((r*normalRadius) • (p.1 : ℂ),ThreeStageMeridian.faceRadius • (p.2 : ℂ)) := by
  let x : strictStrip := ⟨(r • (p.1 : ℂ),(p.2 : ℂ)),by
    have h₁ := mem_sphere_zero_iff_norm.mp p.1.property
    have h₂ := mem_sphere_zero_iff_norm.mp p.2.property
    change ‖r • (p.1 : ℂ)‖ < 1 ∧ ‖(p.2 : ℂ)‖ < 4/3 ∧
      r • (p.1 : ℂ) ≠ 0 ∧ (p.2 : ℂ) ≠ 0
    rw [norm_smul,Real.norm_of_nonneg hr.1.le,h₁,mul_one,h₂]
    exact ⟨hr.2,by norm_num,smul_ne_zero hr.1.ne' (Circle.coe_ne_zero p.1),Circle.coe_ne_zero p.2⟩⟩
  change coreRawRead a (strictStageRead a x) = _
  rw [coreRawRead_native]
  apply Prod.ext
  · change normalRadius • (r • (p.1 : ℂ)) = _
    rw [smul_smul,mul_comm normalRadius]
  · rfl

abbrev rightArmTorusParam {Q : LevelTree} (a : PortIndex Q 1) : S1 × S1 :=
  let e := rightArmPhase (Q.sign 1 a.1 a.2)
  (e,e)

def rightArmTorusNativeSheet {Q : LevelTree} (a : PortIndex Q 1) (v : Plane) : FourSpace :=
  coreRawRead a ((joinedTorus a) ((inwardTorusSource.chart (rightArmTorusParam a)).symm v)).val

def rightArmCoreNativeSheet {Q : LevelTree} (a : PortIndex Q 1) (v : Plane) : FourSpace :=
  coreRawRead a (joinedCore a (rightArmSource a (v.re,v.im))).val

abbrev rightArmCorePlaneParam : Plane := ⟨rightArmContactParam.1,rightArmContactParam.2⟩

theorem rightArmTorusNativeSheet_regular {Q : LevelTree} (a : PortIndex Q 1) :
    let p := rightArmTorusParam a
    let x := inwardTorusSource.chart p p
    DifferentiableAt ℝ (rightArmTorusNativeSheet a) x ∧
      Function.Injective (fderiv ℝ (rightArmTorusNativeSheet a) x) := by
  let p := rightArmTorusParam a
  let T := joinedTorus a
  let r := Row34R3.witnessedRadius
  let hr := Row34R3.witnessedRadius_bounds
  let x := inwardTorusSource.chart p p
  let A₀ := complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 (nativePortAtlas a)
  let Z := sheetCoordinates A₀ inwardTorusSource T p (T p)
  let I := actualInwardTorusImmersion Q a a r hr
  have h := Row34R3.inwardTorus_in_nativeChart Q a r hr p
  have he : rightArmTorusNativeSheet a = stripScaling ∘ Z := by
    funext u
    change stripScaling ((strictNativeChart a).symm ((T _) : Complement Q).val.val) =
      stripScaling ((nativePortAtlas a).chart (T p).val.val ((T _) : Complement Q).val.val)
    rw [nativePortAtlas_chart a h]
  have hd : DifferentiableAt ℝ Z x := (I.smooth p (mem_univ p)).differentiableAt (by simp)
  rw [he]
  change DifferentiableAt ℝ (stripScaling ∘ Z) x ∧ Function.Injective (fderiv ℝ (stripScaling ∘ Z) x)
  refine ⟨stripScaling.differentiableAt.comp x hd,?_⟩
  rw [(stripScaling.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  exact stripScaling_inj5.comp (I.rank_two p (mem_univ p))

theorem rightArmCoreNativeSheet_germ {Q : LevelTree} (a : PortIndex Q 1) :
    rightArmCoreNativeSheet a =ᶠ[𝓝 rightArmCorePlaneParam]
      fun u => rightArmRaw (Q.sign 1 a.1 a.2) (u.re,u.im) := by
  let A : Plane → ℝ × ℝ := fun u => (u.re,u.im)
  have hA : Continuous A := Complex.continuous_re.prodMk Complex.continuous_im
  have ht : Filter.Tendsto A (𝓝 rightArmCorePlaneParam) (𝓝 rightArmContactParam) :=
    hA.continuousAt
  have h := ht.eventually (joinedRightArm_native_germ a)
  filter_upwards [h] with u hu
  obtain ⟨hx,he⟩ := hu
  unfold rightArmCoreNativeSheet
  rw [he,coreRawRead_native]
  exact stripScaling_unscaleGenerator _

theorem rightArmNative_determinant_ne_zero {Q : LevelTree} (a : PortIndex Q 1) :
    let p := rightArmTorusParam a
    let x := inwardTorusSource.chart p p
    let y := rightArmCorePlaneParam
    LinearMap.det ((fderiv ℝ (rightArmTorusNativeSheet a) x).coprod
      (fderiv ℝ (rightArmCoreNativeSheet a) y)).toLinearMap ≠ 0 := by
  let F := rightArmTorusNativeSheet a
  let G := rightArmCoreNativeSheet a
  let H := fun v : FourSpace => (‖v.1‖,‖v.2‖)
  let p := rightArmTorusParam a
  let x := inwardTorusSource.chart p p
  let y := rightArmCorePlaneParam
  let r := Row34R3.witnessedRadius
  let hr := Row34R3.witnessedRadius_bounds
  let T := joinedTorus a
  let A : Plane →L[ℝ] (ℝ × ℝ) := Complex.reCLM.prod Complex.imCLM
  have hA : Function.Injective A := fun _ _ h => Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  change LinearMap.det ((fderiv ℝ F x).coprod (fderiv ℝ G y)).toLinearMap ≠ 0
  have hp := (inwardTorusSource.chart p).left_inv (inwardTorusSource.mem_source p (mem_univ p))
  have hx : F x = coreRawRead a (T p).val := by
    change coreRawRead a (T ((inwardTorusSource.chart p).symm x)).val = _
    rw [show (inwardTorusSource.chart p).symm x = p from hp]
  have h₀ : F x = G y := hx.trans
    (congrArg (fun v : Complement Q => coreRawRead a v.val) (rightArmContact_actual a)).symm
  obtain ⟨hF,hT⟩ := rightArmTorusNativeSheet_regular a
  have hq : rightArmContactParam.1 < 1 := by norm_num [rightArmContactParam]
  have hraw := (rightArmRaw_regular (Q.sign 1 a.1 a.2) rightArmContactParam hq).1
  have hG : DifferentiableAt ℝ G y := by
    have hd : DifferentiableAt ℝ (rightArmRaw (Q.sign 1 a.1 a.2) ∘ A) y :=
      (hraw.differentiableAt (by simp)).comp y A.differentiableAt
    have he : G =ᶠ[𝓝 y] rightArmRaw (Q.sign 1 a.1 a.2) ∘ A := rightArmCoreNativeSheet_germ a
    exact hd.congr_of_eventuallyEq he
  have hn : 0 < normalRadius := by norm_num [normalRadius]
  have hf : 0 < ThreeStageMeridian.faceRadius := by
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,
      GlobalSelfPlumbing.portRadius]
  have hx' : F x = ((r*normalRadius) • (p.1 : ℂ),ThreeStageMeridian.faceRadius • (p.2 : ℂ)) :=
    hx.trans (inwardTorus_raw_coordinates a r hr p)
  have h1 : (F x).1 ≠ 0 := by rw [hx']; exact smul_ne_zero (mul_pos hr.1 hn).ne' (Circle.coe_ne_zero _)
  have h2 : (F x).2 ≠ 0 := by rw [hx']; exact smul_ne_zero hf.ne' (Circle.coe_ne_zero _)
  have hH : DifferentiableAt ℝ H (F x) :=
    (DifferentiableAt.norm ℝ differentiableAt_fst h1).prodMk
      (DifferentiableAt.norm ℝ differentiableAt_snd h2)
  have hFconst : H ∘ F = fun _ => (r*normalRadius,ThreeStageMeridian.faceRadius) := by
    funext w
    let t := (inwardTorusSource.chart p).symm w
    change H (coreRawRead a (T t).val) = _
    rw [inwardTorus_raw_coordinates a r hr t]
    have ht₁ := mem_sphere_zero_iff_norm.mp t.1.property
    have ht₂ := mem_sphere_zero_iff_norm.mp t.2.property
    unfold H
    dsimp only
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (mul_pos hr.1 hn).le,
      Real.norm_of_nonneg hf.le,ht₁,ht₂,mul_one,mul_one]
  have hF₀ : fderiv ℝ (H ∘ F) x = 0 := by
    rw [hFconst]
    exact congrFun (fderiv_const (𝕜 := ℝ) (E := Plane) (r*normalRadius,ThreeStageMeridian.faceRadius)) x
  have ht : Filter.Tendsto A (𝓝 y) (𝓝 rightArmContactParam) := A.continuous.continuousAt
  have he : H ∘ G =ᶠ[𝓝 y] coreContactRadii ∘ A := ht.eventually (joinedRightArm_radii_germ a)
  have hG₀ : Function.Injective (fderiv ℝ (H ∘ G) y) := by
    rw [he.fderiv_eq,((coreContactRadii_regular _ hq).1.comp y A.hasFDerivAt).fderiv]
    exact (coreContactRadii_regular _ hq).2.1.comp hA
  exact coprod_det_of_radial_read F G H x y h₀ hF hG hH hT hF₀ hG₀

end Poincare4D.A9X
