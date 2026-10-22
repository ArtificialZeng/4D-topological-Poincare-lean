import ActualCornerRibbonBridge
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality

private theorem transfer_equal_set_map
    {Y H E F G M : Type} [TopologicalSpace Y] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace G M]
    (J : ModelWithCorners ℝ F G) (K : ModelWithCorners ℝ E H)
    {S T : Set Y} (h : S=T) [ChartedSpace H T]
    (f : M→T) (hf : ContMDiff J K ∞ f) :
    let _ := equalSetChartedSpace (H:=H) h
    ContMDiff J K ∞ ((Homeomorph.setCongr h).symm ∘ f) := by
  subst T
  exact hf

/-- Exact normalization onto the original norm-sphere subtype. -/
def normalizeCellSphere (y : E3) (hy : y≠0) : CellBoundary 3 :=
  ⟨‖y‖⁻¹ • y,by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩

theorem normalize_cellSphere_fixed (u : CellBoundary 3) (hu : u.val≠0) :
    normalizeCellSphere u.val hu=u := by
  apply Subtype.ext
  change ‖u.val‖⁻¹ • u.val=u.val
  rw [u.property]
  simp

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (J : ModelWithCorners ℝ E H) [IsManifold J ∞ M]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Smooth radial normalization is used only on its genuine nonzero
open domain. No global smoothness of the norm at zero is asserted. -/
theorem normalized_cellSphere_smooth (f : M→E3) (hf : ContMDiff J 𝓘(ℝ,E3) ∞ f)
    (hn : ∀ x,f x≠0) :
    ContMDiff J 𝓘(ℝ,E2) ∞ (fun x=>normalizeCellSphere (f x) (hn x)) := by
  have hs : ContMDiff J 𝓘(ℝ,E3) ∞ (fun x=>‖f x‖⁻¹ • f x) := by
    intro x
    have hnorm : ContDiffAt ℝ ∞ (fun y : E3=>‖y‖⁻¹ • y) (f x) :=
      ((contDiffAt_norm ℝ (hn x)).inv (norm_ne_zero_iff.mpr (hn x))).smul contDiffAt_id
    exact hnorm.contMDiffAt.comp x (hf x)
  have hunit : ∀ x,(‖f x‖⁻¹ • f x)∈sphere (0:E3) 1 := by
    intro x
    change dist (‖f x‖⁻¹ • f x) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn x))]
  let q : M→sphere (0:E3) 1 := Set.codRestrict (fun x=>‖f x‖⁻¹ • f x) (sphere (0:E3) 1) hunit
  have hq : ContMDiff J 𝓘(ℝ,E2) ∞ q := hs.codRestrict_sphere hunit
  exact transfer_equal_set_map J 𝓘(ℝ,E2) cellBoundary3_set_eq_sphere q hq

variable {r : ℝ}

def blendedTubeBase (P₀ P₁ : M→NormalSphereProduct r) (θ : M→ℝ) (x : M) : E3 :=
  (1-θ x) • (P₀ x).2.val+θ x • (P₁ x).2.val

def blendedTubeNormal (P₀ P₁ : M→NormalSphereProduct r) (θ : M→ℝ) (x : M) : E2 :=
  (1-θ x) • (P₀ x).1.val+θ x • (P₁ x).1.val

/-- Full-map interpolation in one ACTUAL original tube. The normal ball is
convex; only nonvanishing of the blended sphere vector needs an open
restriction. That restriction contains the ENTIRE equal-map locus.
Both plateau equations are literal full-map equalities, not first-jet data.
No rank or whole-collar success input/conclusion is hidden here. -/
theorem actual_tube_map_interpolation
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (P₀ P₁ : M→NormalSphereProduct r)
    (hP₀ : ContMDiff J NormalProductModel ∞ P₀)
    (hP₁ : ContMDiff J NormalProductModel ∞ P₁)
    (θ : M→ℝ) (hθ : ContMDiff J 𝓘(ℝ,ℝ) ∞ θ)
    (hθI : ∀ x,θ x∈Icc (0:ℝ) 1) :
    ∃ (U : Opens M) (R : U→O),
      (∀ x,x∈U ↔ blendedTubeBase P₀ P₁ θ x≠0) ∧
      (∀ x,P₀ x=P₁ x → x∈U) ∧
      ContMDiff J (𝓡∂ 4) ∞ R ∧
      (∀ x : U,(T.symm (R x)).1.val=blendedTubeNormal P₀ P₁ θ x.val) ∧
      (∀ x : U,(T.symm (R x)).2.val=
        ‖blendedTubeBase P₀ P₁ θ x.val‖⁻¹ • blendedTubeBase P₀ P₁ θ x.val) ∧
      (∀ x : U,P₀ x.val=P₁ x.val → R x=T (P₀ x.val)) ∧
      (∀ x : U,θ x.val=0 → R x=T (P₀ x.val)) ∧
      (∀ x : U,θ x.val=1 → R x=T (P₁ x.val)) := by
  have hb : ContMDiff J 𝓘(ℝ,E3) ∞ (blendedTubeBase P₀ P₁ θ) :=
    (contMDiff_const.sub hθ).smul (cellBoundary3_val_smooth.comp (contMDiff_snd.comp hP₀)) |>.add
      (hθ.smul (cellBoundary3_val_smooth.comp (contMDiff_snd.comp hP₁)))
  have ha : ContMDiff J 𝓘(ℝ,E2) ∞ (blendedTubeNormal P₀ P₁ θ) :=
    (contMDiff_const.sub hθ).smul ((normalBall_val_smooth r).comp (contMDiff_fst.comp hP₀)) |>.add
      (hθ.smul ((normalBall_val_smooth r).comp (contMDiff_fst.comp hP₁)))
  let U : Opens M := ⟨{x | blendedTubeBase P₀ P₁ θ x≠0},
    isClosed_singleton.isOpen_compl.preimage hb.continuous⟩
  have hball (x : M) : ‖blendedTubeNormal P₀ P₁ θ x‖<r := by
    have h0 : (P₀ x).1.val∈ball (0:E2) r := by simpa only [mem_ball,dist_zero_right] using (P₀ x).1.property
    have h1 : (P₁ x).1.val∈ball (0:E2) r := by simpa only [mem_ball,dist_zero_right] using (P₁ x).1.property
    have h := (convex_ball (0:E2) r) h0 h1 (sub_nonneg.mpr (hθI x).2) (hθI x).1 (by ring)
    simpa only [mem_ball,dist_zero_right,blendedTubeNormal] using h
  let A : U→NormalBall r := fun x=>⟨blendedTubeNormal P₀ P₁ θ x.val,hball x.val⟩
  let B : U→CellBoundary 3 := fun x=>normalizeCellSphere (blendedTubeBase P₀ P₁ θ x.val) x.property
  let G : U→NormalSphereProduct r := fun x=>(A x,B x)
  let R : U→O := T ∘ G
  have hv : ContMDiff J J ∞ (Subtype.val : U→M) := contMDiff_subtype_val
  have hA : ContMDiff J 𝓘(ℝ,E2) ∞ A := by
    apply (ContMDiff.subtypeVal_comp_iff (normalBallOpen r) A).mp
    exact ha.comp hv
  have hB : ContMDiff J 𝓘(ℝ,E2) ∞ B := normalized_cellSphere_smooth J _ (hb.comp hv) (fun x=>x.property)
  have heqbase (x : M) (he : P₀ x=P₁ x) : blendedTubeBase P₀ P₁ θ x=(P₀ x).2.val := by
    unfold blendedTubeBase
    rw [←he,←add_smul]
    simp
  refine ⟨U,R,fun _=>Iff.rfl,?_,T.contMDiff.comp (hA.prodMk hB),?_,?_,?_,?_,?_⟩
  · intro x hx
    change blendedTubeBase P₀ P₁ θ x≠0
    rw [heqbase x hx]
    intro h
    have hh := (P₀ x).2.property
    rw [h,norm_zero] at hh
    norm_num at hh
  · intro x
    change (T.symm (T (G x))).1.val=_
    rw [T.symm_apply_apply]
  · intro x
    change (T.symm (T (G x))).2.val=_
    rw [T.symm_apply_apply]
    rfl
  · intro x hx
    apply congrArg T
    apply Prod.ext
    · apply Subtype.ext
      change blendedTubeNormal P₀ P₁ θ x.val=(P₀ x.val).1.val
      unfold blendedTubeNormal
      rw [←hx,←add_smul]
      simp
    · apply Subtype.ext
      change ‖blendedTubeBase P₀ P₁ θ x.val‖⁻¹ • blendedTubeBase P₀ P₁ θ x.val=(P₀ x.val).2.val
      rw [heqbase x.val hx,(P₀ x.val).2.property]
      simp
  · intro x hx
    apply congrArg T
    apply Prod.ext
    · apply Subtype.ext
      change blendedTubeNormal P₀ P₁ θ x.val=(P₀ x.val).1.val
      simp [blendedTubeNormal,hx]
    · apply Subtype.ext
      change ‖blendedTubeBase P₀ P₁ θ x.val‖⁻¹ • blendedTubeBase P₀ P₁ θ x.val=(P₀ x.val).2.val
      simp only [blendedTubeBase,hx,sub_zero,one_smul,zero_smul,add_zero]
      rw [(P₀ x.val).2.property]
      simp
  · intro x hx
    apply congrArg T
    apply Prod.ext
    · apply Subtype.ext
      change blendedTubeNormal P₀ P₁ θ x.val=(P₁ x.val).1.val
      simp [blendedTubeNormal,hx]
    · apply Subtype.ext
      change ‖blendedTubeBase P₀ P₁ θ x.val‖⁻¹ • blendedTubeBase P₀ P₁ θ x.val=(P₁ x.val).2.val
      simp only [blendedTubeBase,hx,sub_self,zero_smul,one_smul,zero_add]
      rw [(P₁ x.val).2.property]
      simp


/-- Matching ACTUAL normal derivatives survive the full normal-coordinate
interpolation, independently of the derivative of the blending coefficient.
This is the rank-preservation calculation needed at the protected edge;
it does not assert immersion on a whole glued neighbourhood. -/
theorem normal_blend_derivative (α β : ℝ→E2) (θ : ℝ→ℝ)
    {t q : ℝ} {ν : E2} (hα : HasDerivAt α ν t) (hβ : HasDerivAt β ν t)
    (hθ : HasDerivAt θ q t) (he : α t=β t) :
    HasDerivAt (fun x=>(1-θ x) • α x+θ x • β x) ν t := by
  have H := (((hasDerivAt_const t (1:ℝ)).fun_sub hθ).fun_smul hα).fun_add (hθ.fun_smul hβ)
  have hvec : ((1-θ t) • ν+(-q) • α t)+(θ t • ν+q • β t)=ν := by
    rw [he]
    module
  simpa only [zero_sub,hvec] using H

end Poincare4D.WholeWhitneyCollar
