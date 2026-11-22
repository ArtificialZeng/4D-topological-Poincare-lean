import A3RPatch
import BoundaryTangentRightInverse
import NativeVerticalRegularity

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open NativeComparisonTransport DifferentialGeometry.Topology
open ActualBoundaryPreservingLevelFlow (physical_height_smooth bottom_tangent_rightInverse
  top_tangent_rightInverse)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def physicalDepth (x : W U) : ℝ := (x.val.2 : ℝ) * (1 - (x.val.2 : ℝ))

theorem physicalDepth_smooth : ContMDiff nativeModel 𝓘(ℝ) ∞ (physicalDepth (U := U)) :=
  (physical_height_smooth U).mul (contMDiff_const.sub (physical_height_smooth U))

theorem physicalDepth_nonneg (x : W U) : 0 ≤ physicalDepth x :=
  mul_nonneg x.val.2.property.1 (sub_nonneg.2 x.val.2.property.2)

theorem physicalDepth_zero_iff (x : W U) : physicalDepth x = 0 ↔ x ∈ cylinderBoundary U := by
  constructor
  · intro hx
    unfold physicalDepth at hx
    rcases mul_eq_zero.mp hx with ht | ht
    · exact Or.inl ⟨x.val.1,Subtype.ext (Prod.ext rfl (Subtype.ext ht.symm))⟩
    · have ht' : (x.val.2 : ℝ) = 1 := by linarith
      have hU : x.val.1 ∈ U :=
        x.property.resolve_left (by intro h; change (x.val.2 : ℝ) < 1 at h; linarith)
      exact Or.inr ⟨⟨x.val.1,hU⟩,Subtype.ext (Prod.ext rfl (Subtype.ext ht'.symm))⟩
  · rintro (⟨p,rfl⟩ | ⟨p,rfl⟩)
    · change (0 : ℝ) * (1 - 0) = 0
      ring
    · change (1 : ℝ) * (1 - 1) = 0
      ring

theorem physicalDepth_regular (x : W U) (hx : physicalDepth x = 0) :
    ¬ Morse.IsCriticalPointAt nativeModel physicalDepth x := by
  let q : ℝ → ℝ := fun t => t * (1-t)
  let t : ℝ := x.val.2
  have hq : HasDerivAt q (1-2*t) t := by
    convert (hasDerivAt_id t).mul ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)) using 1
    · funext u
      rfl
    · change 1 - 2 * t = 1 * (1 - t) + t * (0 - 1)
      ring
  have ht : t = 0 ∨ t = 1 := by
    rcases mul_eq_zero.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (by change 1-t = 0 at h; linarith)
  have ha : 1-2*t ≠ 0 := by rcases ht with h | h <;> rw [h] <;> norm_num
  exact CappedEndRounding.noncritical_of_vertical_derivative U physicalDepth x
    physicalDepth_smooth.contMDiffAt q _ ha hq (fun _ => rfl)

private theorem depth_pair_of_vector (f : W U → ℝ) (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f)
    (x : W U) (hx : physicalDepth x = 0)
    (v : ShellE)
    (hv : mvfderiv nativeModel f x v = 1)
    (hz : mvfderiv nativeModel (BoundaryCompatibleSeed.height U) x v = 0) :
    Surjective (mfderiv nativeModel 𝓘(ℝ,ℝ × ℝ) (fun y => (f y,physicalDepth y)) x) := by
  let a : ShellE →L[ℝ] ℝ := mvfderiv nativeModel f x
  let b : ShellE →L[ℝ] ℝ := mvfderiv nativeModel physicalDepth x
  let q : ℝ → ℝ := fun t => t*(1-t)
  have hq : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) q (BoundaryCompatibleSeed.height U x) := by
    apply (DifferentiableAt.mdifferentiableAt _)
    exact differentiableAt_id.mul (differentiableAt_const _ |>.sub differentiableAt_id)
  have hb : b v = 0 := by
    change mvfderiv nativeModel (q ∘ BoundaryCompatibleSeed.height U) x v = 0
    have hc := mvfderiv_comp_apply x hq ((physical_height_smooth U).mdifferentiableAt (by simp)) v
    exact hc.trans ((congrArg (fun t : ℝ => mvfderiv 𝓘(ℝ) q (BoundaryCompatibleSeed.height U x) t)
      hz).trans (map_zero _))
  have hbn : b ≠ 0 := physicalDepth_regular x hx
  obtain ⟨w,hw⟩ : ∃ w : ShellE, b w ≠ 0 := by
    by_contra! h
    apply hbn
    apply ContinuousLinearMap.ext
    exact h
  have hfdf : HasMFDerivAt nativeModel 𝓘(ℝ) f x a :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have hbdf : HasMFDerivAt nativeModel 𝓘(ℝ) physicalDepth x b :=
    (physicalDepth_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have hab : HasMFDerivAt nativeModel 𝓘(ℝ,ℝ × ℝ) (fun y => (f y,physicalDepth y)) x (a.prod b) :=
    ⟨hfdf.1.prodMk hbdf.1,hfdf.2.prodMk hbdf.2⟩
  change ∀ p : ℝ × ℝ, ∃ v : ShellE,
    (mfderiv nativeModel 𝓘(ℝ,ℝ × ℝ) (fun y => (f y,physicalDepth y)) x) v = p
  intro p
  let z := (p.2 / b w) • w
  have hz' : b z = p.2 := by
    rw [map_smul]
    exact div_mul_cancel₀ _ hw
  refine ⟨z+(p.1-a z) • v,?_⟩
  have he := hab.mfderiv
  change (mfderiv nativeModel 𝓘(ℝ,ℝ × ℝ) (fun y => (f y,physicalDepth y)) x :
    ShellE →L[ℝ] ℝ × ℝ) = a.prod b at he
  rw [he]
  apply Prod.ext
  · change a (z+(p.1-a z) • v) = p.1
    simp only [map_add,map_smul,show a v = 1 from hv,smul_eq_mul,mul_one,add_sub_cancel]
  · change b (z+(p.1-a z) • v) = p.2
    simp only [map_add,map_smul,hb,hz',smul_zero,add_zero]

theorem physical_depth_pair_rank (f : W U → ℝ) (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f)
    (x : W U) (h : physicalDepth x = 0)
    (hbottom : ∀ p : P, bottom (U : Set P) p = x →
      ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun q : P => f (bottom (U : Set P) q)) p)
    (htop : ∀ p : U, top (U : Set P) p = x →
      ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun q : U => f (top (U : Set P) q)) p) :
    Surjective (mfderiv nativeModel 𝓘(ℝ,ℝ × ℝ) (fun y => (f y,physicalDepth y)) x) := by
  rcases (physicalDepth_zero_iff x).1 h with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · obtain ⟨R,h₁,h₂⟩ := bottom_tangent_rightInverse U f hf p (hbottom p rfl)
    exact depth_pair_of_vector f hf _ h (R 1)
      (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h₁)
      (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h₂)
  · obtain ⟨R,h₁,h₂⟩ := top_tangent_rightInverse U f hf p (htop p rfl)
    exact depth_pair_of_vector f hf _ h (R 1)
      (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h₁)
      (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h₂)

theorem positive_physicalDepth_meets (S : Set (W U)) (hS : IsOpen S) (hn : S.Nonempty) :
    ∃ x ∈ S, 0 < physicalDepth x := by
  obtain ⟨x,hx⟩ := hn
  let C := CappedEndRounding.verticalCurve U x
  have hc := (CappedEndRounding.contMDiff_verticalCurve (E := Euclidean4) U x).continuous
  have hU : x.val.2 ∈ C ⁻¹' S := by change C x.val.2 ∈ S; simpa [C] using hx
  let V : Set unitInterval := {t | (t : ℝ) ∈ Ioo 0 1}
  have hVimg : Subtype.val '' V = Ioo (0 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hu
      exact ⟨⟨u,le_of_lt hu.1,le_of_lt hu.2⟩,hu,rfl⟩
  have hcl : x.val.2 ∈ closure V := by
    apply closure_subtype.mpr
    rw [hVimg,closure_Ioo zero_ne_one]
    exact x.val.2.property
  obtain ⟨u,hu,hV⟩ := mem_closure_iff.mp hcl _ (hS.preimage hc) hU
  have hmid : 0 < (C u).val.2.val ∧ (C u).val.2.val < 1 := by
    change 0 < ((x.val.2 : ℝ)+(u:ℝ))/2 ∧ ((x.val.2 : ℝ)+(u:ℝ))/2 < 1
    have hp : (u:ℝ) ∈ Ioo 0 1 := hV
    constructor <;> linarith [x.val.2.property.1,x.val.2.property.2,hp.1,hp.2]
  exact ⟨C u,hu,mul_pos hmid.1 (sub_pos.mpr hmid.2)⟩

end Poincare4D.H2F
