import H3YModelBCompl
noncomputable section
set_option autoImplicit false

-- === BEGIN H3YModelLift ===
section Mod_H3YModelLift
-- stripped: import H3YModelBCompl
/-! # H3YModelLift — Level transport, shadow annulus, framing lift, and `bActiveModelSceneR5F` (MODEL).
MODEL ONLY: lives in `ℝ × ModelFour`, not the anchored H2/H3 object. -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y.Model
open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)
open Poincare4D.CoreCassonTarget (OpenAttachingRegion)

/-! ## 1. Homeomorphism transport of `SimplyConnectedSet`, `Pi1Negligible`, and framing -/

def homeoC {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : C(X, Y) :=
  ⟨e, e.continuous⟩

theorem pathConnectedSpace_of_univ {X : Type*} [TopologicalSpace X]
    (h : IsPathConnected (univ : Set X)) : PathConnectedSpace X := by
  rcases h with ⟨x, _, hx⟩
  exact ⟨⟨x⟩, fun a b => (hx (mem_univ a)).joined.symm.trans (hx (mem_univ b)).joined⟩

theorem simplyConnected_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} (hA : SimplyConnectedSet A) : SimplyConnectedSet (e '' A) := by
  refine ⟨hA.1.image e.continuous, fun y γ => ?_⟩
  have hf_mem : ∀ z : (e '' A : Set Y), e.symm z.val ∈ A := fun z => by
    rcases z.property with ⟨a, ha, he⟩; rwa [← he, e.symm_apply_apply]
  let x : A := ⟨e.symm y.val, hf_mem y⟩
  let f : C((e '' A : Set Y), A) :=
    ⟨fun z => ⟨e.symm z.val, hf_mem z⟩, (e.symm.continuous.comp continuous_subtype_val).subtype_mk hf_mem⟩
  let g : C(A, (e '' A : Set Y)) :=
    ⟨fun z => ⟨e z.val, mem_image_of_mem e z.property⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk (fun z => mem_image_of_mem e z.property)⟩
  have hgf : ∀ z : (e '' A : Set Y), g (f z) = z := fun z => Subtype.ext (e.apply_symm_apply z.val)
  let γA : Path x x := γ.map f.continuous
  have hnull := (hA.2 x γA).map g
  have hxy : g x = y := Subtype.ext (e.apply_symm_apply y.val)
  have h1 : ∀ t, (γA.map g.continuous) t = γ t := fun t => Subtype.ext (congrArg Subtype.val (hgf (γ t)))
  have h2 : ∀ t, ((Path.refl x).map g.continuous) t = (Path.refl y) t := fun _ => hxy
  rcases hnull with ⟨F⟩
  exact mkPathHomotopy ⟨fun st => F st, F.continuous⟩
    (fun t => (F.map_zero_left t).trans (h1 t)) (fun t => (F.map_one_left t).trans (h2 t))
    (fun s => (F.prop' s 0 (Or.inl rfl)).trans ((h1 0).trans γ.source))
    (fun s => (F.prop' s 1 (Or.inr rfl)).trans ((h1 1).trans γ.target))

theorem pi1Negligible_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {K : Set X} (hX : SimplyConnectedSet (univ : Set X))
    (hC : SimplyConnectedSet Kᶜ) : Pi1Negligible (e '' K) := by
  have hY : SimplyConnectedSet (univ : Set Y) := by
    have : e '' (univ : Set X) = univ := image_univ.trans e.surjective.range_eq
    rw [← this]; exact simplyConnected_homeo e hX
  have hCY : SimplyConnectedSet (e '' K)ᶜ := by
    have : e '' Kᶜ = (e '' K)ᶜ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩ ⟨x', hx', he⟩; exact hx (e.injective he ▸ hx')
      · intro hy; exact ⟨e.symm y, fun hk => hy ⟨e.symm y, hk, e.apply_symm_apply y⟩, e.apply_symm_apply y⟩
    rw [← this]; exact simplyConnected_homeo e hC
  exact pi1Negligible_of_simplyConnected hY hCY

def modelFraming_mapHomeo {L : Type} [TopologicalSpace L] (e : ModelFour ≃ₜ L) :
    GenericSourceFramingRead (by linarith [r0_pos] : r0 / 2 < r0)
      ((homeoC e).comp modelTargetFrame) rModel rModel_ok
      ((homeoC e).comp modelGluedDisk)
      (range ((e ∘ toModelFour0) ∘ dStd)) (range ((e ∘ toModelFour0) ∘ aStd)) where
  outer :=
    { reference := modelRef
      collar := modelCollar.trans e.toOpenPartialHomeomorph
      center_domain := fun z => ⟨trivial, ⟨(modelOuterRay.center_domain z).2, trivial⟩⟩
      center_read := fun _ => rfl
      sample_domain := fun z => ⟨trivial, ⟨(modelOuterRay.sample_domain z).2, trivial⟩⟩
      sample_normal := modelOuterRay.sample_normal
      d_read := fun x hx => by
        rw [← modelOuterRay.d_read x hx.1]
        constructor
        · rintro ⟨s, hs⟩; exact ⟨s, e.injective hs⟩
        · rintro ⟨s, hs⟩; exact ⟨s, congrArg e hs⟩
      a_read := fun x hx => by
        rw [← modelOuterRay.a_read x hx.1]
        constructor
        · rintro ⟨s, hs⟩; exact ⟨s, e.injective hs⟩
        · rintro ⟨s, hs⟩; exact ⟨s, congrArg e hs⟩ }
  tube := modelTube.trans e.toOpenPartialHomeomorph
  center_read := fun z => ⟨⟨(modelFramingRead.center_read z).1, trivial⟩, rfl⟩
  seam_in := fun z => ⟨trivial, by
    change e.symm (e (collarSeamProbe (by linarith [r0_pos] : r0 / 2 < r0) modelTargetFrame rModel rModel_ok z)) ∈ modelTube.target
    rw [e.symm_apply_apply]; exact modelFramingRead.seam_in z⟩
  outer_in := fun z => ⟨trivial, by
    change e.symm (e (modelOuterRay.sample z)) ∈ modelTube.target
    rw [e.symm_apply_apply]; exact modelFramingRead.outer_in z⟩
  seam_base := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).1 = z.val
    rw [e.symm_apply_apply]; exact modelFramingRead.seam_base z
  outer_base := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).1 = 2 * z.val
    rw [e.symm_apply_apply]; exact modelFramingRead.outer_base z
  seam_nonzero := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).2 ≠ 0
    rw [e.symm_apply_apply]; exact modelFramingRead.seam_nonzero z
  outer_nonzero := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).2 ≠ 0
    rw [e.symm_apply_apply]; exact modelFramingRead.outer_nonzero z

theorem modelFraming_mapHomeo_defect_zero {L : Type} [TopologicalSpace L] (e : ModelFour ≃ₜ L) :
    (modelFraming_mapHomeo e).defect = 0 := by
  have heq : (modelFraming_mapHomeo e).outerGauge = (modelFraming_mapHomeo e).seamGauge := by
    ext z
    have h1 : normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample
        (modelFraming_mapHomeo e).outer_in z = normalProbe rModel := by
      change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).2 = normalProbe rModel
      rw [e.symm_apply_apply]; change (modelRefHomeo.symm (modelRefHomeo (2 * z.val, normalProbe rModel))).2 = _; simp
    have h2 : normalValue (modelFraming_mapHomeo e).tube
        (collarSeamProbe _ ((homeoC e).comp modelTargetFrame) rModel rModel_ok)
        (modelFraming_mapHomeo e).seam_in z = normalProbe rModel := by
      change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).2 = normalProbe rModel
      rw [e.symm_apply_apply]; change (modelRefHomeo.symm (modelRefHomeo (z.val, normalProbe rModel))).2 = _; simp
    change normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample (modelFraming_mapHomeo e).outer_in z /
        ((‖normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample (modelFraming_mapHomeo e).outer_in z‖ : ℝ) : ℂ) =
      normalValue (modelFraming_mapHomeo e).tube (collarSeamProbe _ ((homeoC e).comp modelTargetFrame) rModel rModel_ok)
          (modelFraming_mapHomeo e).seam_in z /
        ((‖normalValue (modelFraming_mapHomeo e).tube (collarSeamProbe _ ((homeoC e).comp modelTargetFrame) rModel rModel_ok)
          (modelFraming_mapHomeo e).seam_in z‖ : ℝ) : ℂ)
    rw [h1, h2]
  unfold GenericSourceFramingRead.defect; rw [heq, sub_self]

/-! ## 2. Clean shadow annulus `modelShadow` and root loop `modelRoot` on `ModelFour` -/

private theorem modelRoot_mem (t : unitInterval) :
    ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t) ∈ Metric.sphere (0 : ℂ) (rootR unaryTree) := by
  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  change (1 / 2 : ℝ) * ‖psiInv (loopC t)‖ = r0
  rw [psiInv_norm, loopC_mu]; ring

def modelRoot : C(unitInterval, OpenAttachingRegion unaryTree) :=
  ⟨fun t => (⟨((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), modelRoot_mem t⟩,
    ⟨0, by rw [mem_ball_zero_iff, norm_zero]; unfold GlobalSelfPlumbing.normalRadius; norm_num⟩),
   ((continuous_const.mul (psi.symm.continuous.comp loopC.continuous)).subtype_mk modelRoot_mem).prodMk continuous_const⟩

theorem modelRoot_covers (z : OpenAttachingRegion unaryTree) (hz : (z.2 : ℂ) = 0) :
    ∃ t, modelRoot t = z := by
  have hmu : mu (psi (2 * z.1.val) - c0) = 1 := by
    change mu (psiFun (2 * z.1.val) - c0) = 1
    rw [psiFun_mu, norm_mul, Complex.norm_ofNat, mem_sphere_zero_iff_norm.mp z.1.property]
    change 2 * r0 / (2 * r0) = 1; exact div_self (mul_pos two_pos r0_pos).ne'
  obtain ⟨t, ht⟩ := loopC_surj hmu
  refine ⟨t, Prod.ext (Subtype.ext ?_) (Subtype.ext hz.symm)⟩
  change ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t) = z.1.val
  rw [ht, psi.symm_apply_apply]; push_cast; ring

def modelShadow : C(unitInterval × unitInterval, ModelFour) :=
  ⟨fun st => toModelFour0 (modelRef ((((1 + st.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st.2), 0)),
   continuous_toModelFour0.comp (modelRefHomeo.continuous.comp
     (((Complex.continuous_ofReal.comp ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 2)).mul
       (psi.symm.continuous.comp (loopC.continuous.comp continuous_snd))).prodMk continuous_const))⟩

theorem modelShadow_mu (st : unitInterval × unitInterval) :
    mu (⟨(modelShadow st).val.1 0, (modelShadow st).val.1 1⟩ - c0) = (1 + st.1.val) / 2 := by
  change mu (psiFun ((((1 + st.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st.2)) - c0) = (1 + st.1.val) / 2
  rw [psiFun_mu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [st.1.property.1])]
  change (1 + st.1.val) / 2 * ‖psiInv (loopC st.2)‖ / (2 * r0) = (1 + st.1.val) / 2
  rw [psiInv_norm, loopC_mu]; field_simp [r0_pos.ne']

theorem modelShadow_x0_le_one (st : unitInterval × unitInterval) :
    |(modelShadow st).val.1 0| ≤ 1 := by
  have hle : mu (⟨(modelShadow st).val.1 0, (modelShadow st).val.1 1⟩ - c0) ≤ 1 := by
    rw [modelShadow_mu]; linarith [st.1.property.2]
  have hhd := (mu_le_iff_halfDisk _).mp hle
  rw [sub_add_cancel] at hhd; dsimp at hhd; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem modelShadow_injective : InjOn modelShadow {st : unitInterval × unitInterval | st.2.val < 1} := by
  intro st1 h1 st2 h2 heq
  have hs : st1.1 = st2.1 := Subtype.ext (by
    have hm1 := modelShadow_mu st1; have hm2 := modelShadow_mu st2
    rw [heq] at hm1; linarith)
  have hre : modelRef ((((1 + st1.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st1.2), 0) =
      modelRef ((((1 + st2.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st2.2), 0) :=
    congrArg (fun p : ModelFour => p.val.1) heq
  have hz := congrArg Prod.fst (modelRefHomeo.injective hre)
  rw [hs] at hz
  have hne : (((1 + st2.1.val) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [st2.1.property.1] : (1 + st2.1.val) / 2 ≠ 0)
  have hloop : loopC st1.2 = loopC st2.2 := psi.symm.injective (mul_left_cancel₀ hne hz)
  exact Prod.ext hs (loopC_injOn h1 h2 hloop)

/-! ## 3. Minimal 4-handle active counts (`minActive4`) & `bActiveModelSceneR5F` -/

def mB2 : ℕ → ℕ | 1 => 1 | _ => 0
def mB3 : ℕ → ℕ | 1 => 1 | _ => 0
def mX2 (_ : ℕ) : ℕ := 0
def mX3 : ℕ → ℕ | 0 => 1 | 1 => 1 | _ => 0
def mBcount : ℕ → ℕ | 1 => 1 | _ => 0

def exchEquiv : ∀ i, Fin (mX3 i) ≃ Fin (mX2 i) ⊕ (Fin (mB2 i) ⊕ Fin (mB3 (i + 1)))
  | 0 => { toFun := fun j => Sum.inr (Sum.inr j), invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j,
           left_inv := fun _ => rfl, right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr _) => rfl }
  | 1 => { toFun := fun j => Sum.inr (Sum.inl j), invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j | Sum.inr (Sum.inr j) => j.elim0,
           left_inv := fun _ => rfl, right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr j) => j.elim0 }
  | _ + 2 => { toFun := fun j => j.elim0, invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j.elim0,
               left_inv := fun j => j.elim0, right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j.elim0 }

def mBHeight (i : ℕ) : ℝ := 2 * (i : ℝ)
def mXHeight (i : ℕ) : ℝ := 2 * (i : ℝ) + 1

def lvl (h : ℝ) : ModelFour ≃ₜ ({p : ℝ × ModelFour | p.1 = h} : Set (ℝ × ModelFour)) where
  toFun x := ⟨(h, x), rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext p.property.symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

theorem lvl_isPathConnected_univ (h : ℝ) :
    IsPathConnected (univ : Set ({p : ℝ × ModelFour | p.1 = h} : Set (ℝ × ModelFour))) := by
  rw [← image_univ.trans (lvl h).surjective.range_eq]; exact (simplyConnected_homeo (lvl h) modelFour_simplyConnected).1
theorem pi1Negligible_empty_lvl (h : ℝ) :
    Pi1Negligible (X := ({p : ℝ × ModelFour | p.1 = h} : Set (ℝ × ModelFour))) ∅ := by
  have hu : SimplyConnectedSet (univ : Set ({p : ℝ × ModelFour | p.1 = h} : Set (ℝ × ModelFour))) := by
    rw [← image_univ.trans (lvl h).surjective.range_eq]; exact simplyConnected_homeo (lvl h) modelFour_simplyConnected
  exact pi1Negligible_of_simplyConnected hu (by rwa [compl_empty])

/-- The coherent B-active **MODEL** scene `bActiveModelSceneR5F : H3SceneR5F`.
MODEL ONLY: lives in `ℝ × ModelFour`, not the actual anchored `W U`. -/
def bActiveModelSceneR5F : H3SceneR5F where
  Amb := ℝ × ModelFour
  topAmb := inferInstance
  t2Amb := inferInstance
  height p := p.1
  flowMap t p := (p.1 + t, p.2)
  flowDom := univ
  critical := ∅
  flow_zero w := ⟨trivial, Prod.ext (add_zero _) rfl⟩
  flow_strict w t _ ht _ := lt_add_of_pos_right w.1 ht
  Boffset i := mBHeight i - H3.dir i * (1 / 2)
  Bscale _ := 1
  Bscale_pos _ := one_pos
  Bcut1 _ := 1 / 2
  Xoffset i := mXHeight i - H3.dir i * (1 / 2)
  Xscale _ := 1
  Xscale_pos _ := one_pos
  Xcut1 _ := 1 / 2
  FixedCharB _ := PUnit
  FixedCharX _ := PUnit
  charBVal i _ := (mBHeight i, topBase)
  charXVal i _ := (mXHeight i, topBase)
  charBHeight _ _ := 1 / 2
  charXHeight _ _ := 1 / 2
  B_height i _ := by dsimp [mBHeight]; ring
  X_height i _ := by dsimp [mXHeight]; ring
  slabCount := 6
  slabCarrier i s := {p : ℝ × ModelFour | p.1 = mBHeight i + (s.val : ℝ) / 10}
  Bcarrier i := {p | p.1 = mBHeight i}
  Xcarrier i := {p | p.1 = mXHeight i}
  Bmiddle i := {p | p.1 = mBHeight i}
  Xmiddle i := {p | p.1 = mXHeight i}
  Xlower i := {p | p.1 = mXHeight i}
  N1 i := {p | p.1 = mBHeight i}
  N7 i := {p | p.1 = mBHeight i}
  M1 i := {p | p.1 = mXHeight i}
  M2 i := {p | p.1 = mXHeight i}
  N1_sub_N7 _ := subset_rfl
  Bmiddle_sub_N7 _ := subset_rfl
  M1_sub_M2 _ := subset_rfl
  charB_in_Bmiddle _ _ := rfl
  charX_in_Xmiddle _ _ := rfl
  N1_bdry _ := ∅
  N7_bdry _ := ∅
  B2 := mB2
  B3 := mB3
  X2 := mX2
  X3 := mX3
  AIndex i := Fin (mX3 i)
  unverifiedMap _ := LinearMap.id
  cellularBoundary i := (LinearEquiv.funCongrLeft ℤ ℤ (exchEquiv i).symm).toLinearMap
  excision i := (LinearEquiv.funCongrLeft ℤ ℤ (exchEquiv i).symm).bijective
  origD i _ := (homeoC (lvl (mXHeight i))).comp modelM2Sphere
  augA i _ := range ((homeoC (lvl (mXHeight i))).comp modelM2Sphere)
  Bcount := mBcount
  Btree _ _ := unaryTree
  BtowerCarrier i _ := lvl (mBHeight i) '' modelTowerCarrier
  BplusCarrier i _ := lvl (mXHeight i) '' modelTowerCarrier
  BtargetRoot i _ := (homeoC (lvl (mBHeight i))).comp modelTargetRoot
  BplusRoot i _ := (homeoC (lvl (mXHeight i))).comp modelTargetRoot
  BtargetRoot_in i _ z := ⟨modelTargetRoot z, ⟨rfl, by
    change mu (psiFun z.1.val - c0) ≤ 1 / 2
    rw [psiFun_mu, mem_sphere_zero_iff_norm.mp z.1.property]
    change r0 / (2 * r0) ≤ 1 / 2; rw [div_le_iff₀ (mul_pos two_pos r0_pos)]; linarith,
    le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property)),
    le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property))⟩, rfl⟩
  BplusRoot_in i _ z := ⟨modelTargetRoot z, ⟨rfl, by
    change mu (psiFun z.1.val - c0) ≤ 1 / 2
    rw [psiFun_mu, mem_sphere_zero_iff_norm.mp z.1.property]
    change r0 / (2 * r0) ≤ 1 / 2; rw [div_le_iff₀ (mul_pos two_pos r0_pos)]; linarith,
    le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property)),
    le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property))⟩, rfl⟩
instance : NeZero (bActiveModelSceneR5F.Bcount 1) := ⟨Nat.one_ne_zero⟩
instance : NeZero (bActiveModelSceneR5F.B3 1) := ⟨Nat.one_ne_zero⟩
instance : NeZero (bActiveModelSceneR5F.B2 1) := ⟨Nat.one_ne_zero⟩
instance : NeZero (bActiveModelSceneR5F.X3 0) := ⟨Nat.one_ne_zero⟩
instance : NeZero (bActiveModelSceneR5F.X3 1) := ⟨Nat.one_ne_zero⟩
end Poincare4D.H3Y.Model
end Mod_H3YModelLift

