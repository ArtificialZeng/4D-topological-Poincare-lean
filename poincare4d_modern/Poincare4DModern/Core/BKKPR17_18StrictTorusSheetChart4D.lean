import Poincare4DModern.Core.BKKPR17_18SymContract4D
import Poincare4DModern.Core.OAIRootBaseMeridianTransport4D

/-! Actual local product charts on *every* strict punctured-torus
piece of a model surface stage. The fixed torus chart is moved by
global product rotations. The model seam equations, not an assumed
global Euclidean chart, exclude spurious base-sheet contacts. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private lemma torusSheet_angle (θ : BoundaryS1) : ∃ a : ℝ, rotAngle2D a torusBaseE0 = (θ:Euc2) := by
  let z : ℂ := ⟨(θ:Euc2) 0,(θ:Euc2) 1⟩
  have hzn : ‖z‖=1 := by
    have h1 := EuclideanSpace.norm_sq_eq (θ:Euc2)
    rw [Fin.sum_univ_two,mem_sphere_zero_iff_norm.mp θ.2] at h1
    simp only [Real.norm_eq_abs,sq_abs] at h1
    have h2 : ‖z‖ ^ 2 = ((θ:Euc2) 0)^2+((θ:Euc2) 1)^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]; simp [z,sq]
    nlinarith [norm_nonneg z]
  refine ⟨z.arg,?_⟩
  ext i; fin_cases i
  · simpa [rotAngle2D,torusBaseE0,z,hzn] using
      Complex.cos_arg (show z≠0 by intro h; rw [h,norm_zero] at hzn; norm_num at hzn)
  · simpa [rotAngle2D,torusBaseE0,z,hzn] using Complex.sin_arg z

private def torusSheet_rotate (a c : ℝ) : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => euc2ProdToEuc4
        (rotAngle2D a (euc4ToEuc2Prod z).1,rotAngle2D c (euc4ToEuc2Prod z).2)
      invFun := fun z => euc2ProdToEuc4
        (rotAngle2D (-a) (euc4ToEuc2Prod z).1,rotAngle2D (-c) (euc4ToEuc2Prod z).2)
      left_inv := by
        intro z
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4,←rotAngle2D_add,neg_add_cancel,rotAngle2D_zero]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      right_inv := by
        intro z
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4,←rotAngle2D_add,add_neg_cancel,rotAngle2D_zero]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_rotAngle2D.comp (contDiff_const.prodMk euc4FstCLM.contDiff)).prodMk
      (contDiff_rotAngle2D.comp (contDiff_const.prodMk euc4SndCLM.contDiff)))
  contDiff_invFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_rotAngle2D.comp (contDiff_const.prodMk euc4FstCLM.contDiff)).prodMk
      (contDiff_rotAngle2D.comp (contDiff_const.prodMk euc4SndCLM.contDiff)))

private lemma torusSheet_rot_smul (a t : ℝ) (u : Euc2) :
    rotAngle2D a (t • u) = t • rotAngle2D a u := by
  ext i; fin_cases i <;> simp [rotAngle2D,PiLp.smul_apply,smul_eq_mul] <;> ring

private lemma seamMap_surj_strictTorus {g : ℕ} (hg : 1≤g) (j : Fin g)
    (q : StandardHandle) (hq : q ∈ punctureSeam g j) :
    ∃ p : attachingRegion, punctureSeamMap g hg j p=q := by
  have hq' : ‖q.1.1-punctureCenter g j‖=punctureRadius g := hq
  let u : Euc2 := (punctureRadius g)⁻¹ • (q.1.1-punctureCenter g j)
  have hu : ‖u‖=1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (punctureRadius_pos hg),hq',
      inv_mul_cancel₀ (punctureRadius_pos hg).ne']
  let p : attachingRegion := ⟨(⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,q.2),
    mem_sphere_zero_iff_norm.mpr hu⟩
  refine ⟨p,Prod.ext (Subtype.ext ?_) rfl⟩
  change punctureCenter g j+punctureRadius g • u=q.1.1
  dsimp [u]
  rw [smul_smul,mul_inv_cancel₀ (punctureRadius_pos hg).ne',one_smul,add_comm,sub_add_cancel]

/-- The strict torus skin is genuinely disjoint from the root-base
image, and its normal fiber meets the whole root core exactly in the
zero section. This checks the seam using actual model gluing data. -/
theorem SmoothModelSurfaceStage4D.strictTorus_core_iff
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (θ φ : BoundaryS1) (hstrict : (θ,φ) ∈ torusPuncturedInt2D) (v : ClosedD2) :
    let z := S.torusMap j (torusThickMap θ.1 φ.1 v.1)
    z ∈ S.toThickened.thickening ∧
    (z ∈ S.toThickened.coreSurface ↔ v.1=0) := by
  let x := torusThickMap θ.1 φ.1 v.1
  let z := S.torusMap j x
  have hθφ : (θ,φ) ∈ torusPunctured2D := le_of_lt hstrict
  have hx : x ∈ modelPuncturedTorus4D := ⟨((θ,φ),v),⟨hθφ,trivial⟩,rfl⟩
  have hz : z ∈ S.torusMap j '' modelPuncturedTorus4D := ⟨x,hx,rfl⟩
  have hThick : z ∈ S.toThickened.thickening := by
    rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j,hz⟩)
  have hNoBase : z ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) := by
    intro hb
    have h : z ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (S.torusMap j '' modelPuncturedTorus4D) := ⟨hb,hz⟩
    rw [S.base_inter_torus j] at h
    obtain ⟨_,⟨q,hq,rfl⟩,heq⟩ := h
    obtain ⟨p,hp⟩ := seamMap_surj_strictTorus S.genus_pos j q hq
    rw [←hp,S.seam_glue j p] at heq
    let w := S.seamParam j ⟨p.1.1.1,p.2⟩
    have hw : w.1 ∈ torusPunctured2D := by
      have hw' : ‖(w.1.1:Euc2)-torusBaseE0‖^2+‖(w.1.2:Euc2)-torusBaseE0‖^2=1/16 := w.2
      exact le_of_eq hw'.symm
    have htor : torusThickMap w.1.1.1 w.1.2.1 p.1.2.1 ∈ modelPuncturedTorus4D :=
      ⟨(w.1,p.1.2),⟨hw,trivial⟩,rfl⟩
    have hEq := S.injOn_torus j htor hx heq
    have hArg := torusThickMap_injOn hEq
    have hθφ' : w.1=(θ,φ) := congrArg Prod.fst hArg
    have hW : (θ,φ) ∈ torusPuncturedBdry := hθφ' ▸ w.2
    have he : ‖(θ:Euc2)-torusBaseE0‖^2+‖(φ:Euc2)-torusBaseE0‖^2=1/16 := hW
    exact (ne_of_gt hstrict) he
  refine ⟨hThick,?_⟩
  constructor
  · intro hc
    rw [S.coreSurface_eq] at hc
    rcases hc with hbase | htor
    · exact (hNoBase (image_mono (image_mono inter_subset_left) hbase)).elim
    · obtain ⟨l,q,hq,heq⟩ := mem_iUnion.mp htor
      have hqthick : q ∈ modelPuncturedTorus4D := by
        obtain ⟨p,hp,rfl⟩ := hq
        exact ⟨(p,⟨0,mem_closedBall_self zero_le_one⟩),⟨hp,trivial⟩,rfl⟩
      have hlj : l=j := by
        by_contra hne
        exact Set.disjoint_left.mp (S.torus_pw_disjoint hne) ⟨q,hqthick,heq⟩ hz
      subst l
      have hEq := S.injOn_torus j hqthick hx heq
      obtain ⟨p,hp,rfl⟩ := hq
      have hArg := torusThickMap_injOn hEq
      have hv := congrArg (fun y : (BoundaryS1 × BoundaryS1) × ClosedD2 => y.2.1) hArg
      exact hv.symm
  · intro hv
    rw [S.coreSurface_eq]
    apply Or.inr
    refine mem_iUnion.mpr ⟨j,torusThickMap θ.1 φ.1 0,⟨(θ,φ),hθφ,rfl⟩,?_⟩
    change S.torusMap j (torusThickMap θ.1 φ.1 0) =
      S.torusMap j (torusThickMap θ.1 φ.1 v.1)
    rw [hv]

/-- An actual strict torus-core point has a genuine local smooth
product chart satisfying the fixed-sheet equation, for use in finite
guide coverage. It need not sit in the special torus patch used by
the old symmetric-contraction lemmas. -/
theorem SmoothModelSurfaceStage4D.exists_strictTorus_sheetChart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (θ φ : BoundaryS1) (hstrict : (θ,φ) ∈ torusPuncturedInt2D) :
    ∃ (H : Euc4→M) (W : Set Euc4),
      IsOpen W ∧ euc2ProdToEuc4 (0,0) ∈ W ∧
      H (euc2ProdToEuc4 (0,0)) = S.torusMap j (torusThickMap θ.1 φ.1 0) ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H W ∧
      (∀ z ∈ W, Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z)) ∧
      InjOn H W ∧ Disjoint (H '' W) K ∧
      (∀ z ∈ W, H z ∈ S.toThickened.coreSurface ↔ (euc4ToEuc2Prod z).2=0) := by
  obtain ⟨a,ha⟩ := torusSheet_angle θ
  obtain ⟨c,hc⟩ := torusSheet_angle φ
  have hπ : rotAngle2D Real.pi torusBaseE0=torusAntiE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D,torusBaseE0,torusAntiE0,Real.cos_pi,Real.sin_pi]
  have ha' : rotAngle2D (a-Real.pi) torusAntiE0=θ.1 := by
    rw [←hπ,←rotAngle2D_add,sub_add_cancel,ha]
  let R := torusSheet_rotate (a-Real.pi) c
  let T : Euc4 → Euc4 := R.toEquiv ∘ torusLocalChart4D
  let H := S.torusMap j ∘ T
  let th (z : Euc4) := rotAngle2D (a-Real.pi)
    (rotAngle2D ((euc4ToEuc2Prod z).1 0) torusAntiE0)
  let ph (z : Euc4) := rotAngle2D c
    (rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0)
  have hth_cont : Continuous th := contDiff_rotAngle2D.continuous.comp
    (continuous_const.prodMk (contDiff_rotAngle2D.continuous.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.comp euc4FstCLM.continuous).prodMk
        continuous_const)))
  have hph_cont : Continuous ph := contDiff_rotAngle2D.continuous.comp
    (continuous_const.prodMk (contDiff_rotAngle2D.continuous.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.comp euc4FstCLM.continuous).prodMk
        continuous_const)))
  have hthn (z : Euc4) : ‖th z‖=1 := by
    dsimp [th]; rw [norm_rotAngle2D,norm_rotAngle2D,norm_torusAntiE0]
  have hphn (z : Euc4) : ‖ph z‖=1 := by
    dsimp [ph]; rw [norm_rotAngle2D,norm_rotAngle2D,norm_torusBaseE0]
  have hT (z : Euc4) : T z=torusThickMap (th z) (ph z) (euc4ToEuc2Prod z).2 := by
    change euc2ProdToEuc4 (rotAngle2D (a-Real.pi) (euc4ToEuc2Prod (torusLocalChart4D z)).1,
      rotAngle2D c (euc4ToEuc2Prod (torusLocalChart4D z)).2) = _
    unfold torusLocalChart4D torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,torusSheet_rot_smul,torusSheet_rot_smul]
    rfl
  let W : Set Euc4 := {z | |(euc4ToEuc2Prod z).1 0|<1 ∧
    |(euc4ToEuc2Prod z).1 1|<1 ∧ ‖(euc4ToEuc2Prod z).2‖<1 ∧
    (1/16:ℝ)<‖th z-torusBaseE0‖^2+‖ph z-torusBaseE0‖^2}
  have hWo : IsOpen W := by
    apply (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.comp
      euc4FstCLM.continuous).abs) continuous_const).inter
    apply (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.comp
      euc4FstCLM.continuous).abs) continuous_const).inter
    apply (isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
    exact isOpen_lt continuous_const
      (((hth_cont.sub continuous_const).norm.pow 2).add ((hph_cont.sub continuous_const).norm.pow 2))
  have hth0 : th (euc2ProdToEuc4 (0,0))=θ.1 := by
    dsimp [th]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,PiLp.zero_apply,rotAngle2D_zero,ha']
  have hph0 : ph (euc2ProdToEuc4 (0,0))=φ.1 := by
    dsimp [ph]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,PiLp.zero_apply,rotAngle2D_zero,hc]
  have h0 : euc2ProdToEuc4 (0,0) ∈ W := by
    change |(euc4ToEuc2Prod (euc2ProdToEuc4 (0,0))).1 0|<1 ∧
      |(euc4ToEuc2Prod (euc2ProdToEuc4 (0,0))).1 1|<1 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (0,0))).2‖<1 ∧ _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,hth0,hph0]
    exact ⟨by simp,by simp,by simp,hstrict⟩
  let θ' (z : Euc4) : BoundaryS1 := ⟨th z,mem_sphere_zero_iff_norm.mpr (hthn z)⟩
  let φ' (z : Euc4) : BoundaryS1 := ⟨ph z,mem_sphere_zero_iff_norm.mpr (hphn z)⟩
  let v' (z : Euc4) (hz : z∈W) : ClosedD2 := ⟨(euc4ToEuc2Prod z).2,
    mem_closedBall_zero_iff.mpr hz.2.2.1.le⟩
  have hGeo (z : Euc4) (hz : z∈W) :=
    S.strictTorus_core_iff j (θ' z) (φ' z) hz.2.2.2 (v' z hz)
  have hTsub (z : Euc4) (hz : z∈W) : T z∈modelPuncturedTorus4D :=
    ⟨((θ' z,φ' z),v' z hz),⟨hz.2.2.2.le,trivial⟩,(hT z).symm⟩
  have hTcd : ContDiff ℝ ∞ T := R.contDiff_toFun.comp contDiff_torusLocalChart4D
  have hTbij (z : Euc4) (hz : z∈W) : Bijective (fderiv ℝ T z) := by
    rw [show T=R.toEquiv ∘ torusLocalChart4D from rfl,
      fderiv_comp z ((R.contDiff_toFun.differentiable (by simp)) _)
        ((contDiff_torusLocalChart4D.differentiable (by simp)) _)]
    exact (R.bijective_fderiv _).comp
      (torusLocalChart4D_bijective_fderiv hz.1 hz.2.1 (hz.2.2.1.trans (by norm_num)))
  have hDom (z : Euc4) (hz : z∈W) := S.torus_subset_dom j (hTsub z hz)
  have hHcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H W :=
    (S.contMDiffOn_torusMap j).comp hTcd.contMDiff.contMDiffOn hDom
  have hHbij (z : Euc4) (hz : z∈W) : Bijective
      (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z) := by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (T z)) ∘ S.torusMap j) (T z) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (hDom z hz))
      have hch := (contMDiffAt_iff.mp hcd).2
      simpa [modelWithCornersSelf_coe,Function.comp_def] using
        (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    change Bijective (fderiv ℝ ((chartAt Euc4 (S.torusMap j (T z)) ∘ S.torusMap j) ∘ T) z)
    rw [fderiv_comp z h1 ((hTcd.differentiable (by simp)) _)]
    exact (S.bij_fderiv_torusMap j _ (hDom z hz)).comp (hTbij z hz)
  refine ⟨H,W,hWo,h0,?_,hHcd,hHbij,?_,?_,?_⟩
  · change S.torusMap j (T (euc2ProdToEuc4 (0,0)))=_
    rw [hT,hth0,hph0,euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro z hz w hw heq
    have he := S.injOn_torus j (hTsub z hz) (hTsub w hw) heq
    apply torusLocalChart4D_injOn
      ⟨hz.1.le,hz.2.1.le,hz.2.2.1.trans (by norm_num)⟩
      ⟨hw.1.le,hw.2.1.le,hw.2.2.1.trans (by norm_num)⟩
    exact R.toEquiv.injective he
  · apply S.toThickened.disjoint_K.mono_left
    rintro _ ⟨z,hz,rfl⟩
    change S.torusMap j (T z) ∈ S.toThickened.thickening
    rw [hT]
    exact (hGeo z hz).1
  · intro z hz
    change S.torusMap j (T z) ∈ S.toThickened.coreSurface ↔ _
    rw [hT]
    exact (hGeo z hz).2

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.strictTorus_core_iff
#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.exists_strictTorus_sheetChart
