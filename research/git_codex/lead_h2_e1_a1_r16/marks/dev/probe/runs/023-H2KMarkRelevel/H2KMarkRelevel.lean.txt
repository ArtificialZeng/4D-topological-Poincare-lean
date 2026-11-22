import H2KSqueezeInterior

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def markRelevel (f : ℝ → ℝ) (x : W U) : W U :=
  if h : f (level U x) ∈ Ioo (0:ℝ) 1 then
    ⟨(x.val.1,⟨_,h.1.le,h.2.le⟩),Or.inl h.2⟩
  else x

theorem markRelevel_read {f : ℝ → ℝ} {x : W U} (h : f (level U x) ∈ Ioo (0:ℝ) 1) :
    (markRelevel f x).val.1 = x.val.1 ∧ level U (markRelevel f x) = f (level U x) := by
  rw [markRelevel,dite_eq_left h]
  exact ⟨rfl,rfl⟩

theorem markRelevel_smoothAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x : W U}
    (hx : f (level U x) ∈ Ioo (0:ℝ) 1) :
    ContMDiffAt nativeModel nativeModel ∞ (markRelevel f) x := by
  let g := fun y : W U => f (level U y)
  have hg : ContMDiff nativeModel 𝓘(ℝ) ∞ g := hf.contMDiff.comp level_smooth
  have H : g ⁻¹' Ioo (0:ℝ) 1 ∈ 𝓝 x :=
    (isOpen_Ioo.preimage hg.continuous).mem_nhds hx
  have hI : ContMDiffAt nativeModel (𝓡∂ 1) ∞
      (fun y => projIcc 0 1 zero_le_one (g y)) x :=
    (contMDiffOn_projIcc.comp hg.contMDiffOn
      (fun _ hy => Ioo_subset_Icc_self hy)).contMDiffAt H
  apply (ContMDiffAt.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _ x).1
  have hb : ContMDiff nativeModel 𝓘(ℝ,Euclidean4) ∞ (fun y : W U => y.val.1) :=
    contMDiff_fst.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U))
  apply (hb.contMDiffAt.prodMk hI).congr_of_eventuallyEq
  filter_upwards [H] with y hy
  have h := markRelevel_read (show f (level U y) ∈ Ioo (0:ℝ) 1 from hy)
  exact Prod.ext h.1 (Subtype.ext
    (h.2.trans (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy))).symm))

theorem markRelevel_comp_eq {f g : ℝ → ℝ} {x : W U}
    (hf : f (level U x) ∈ Ioo (0:ℝ) 1)
    (hg : g (f (level U x)) = level U x) (hx : level U x ∈ Ioo (0:ℝ) 1) :
    markRelevel g (markRelevel f x) = x := by
  have h₁ := markRelevel_read hf
  have h₂ : g (level U (markRelevel f x)) ∈ Ioo (0:ℝ) 1 := by rwa [h₁.2,hg]
  have h₃ := markRelevel_read h₂
  exact Subtype.ext (Prod.ext (h₃.1.trans h₁.1)
    (Subtype.ext (h₃.2.trans ((congrArg g h₁.2).trans hg))))

theorem markRelevel_surjective_derivative {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (he : LeftInverse f g) (he' : LeftInverse g f)
    {x : W U} (hx : level U x ∈ Ioo (0:ℝ) 1) (hfx : f (level U x) ∈ Ioo (0:ℝ) 1) :
    Surjective (mfderiv nativeModel nativeModel (markRelevel f) x) := by
  let z := markRelevel f x
  have hright : markRelevel g z = x := markRelevel_comp_eq hfx (he' _) hx
  have hg' : g (level U z) ∈ Ioo (0:ℝ) 1 := by
    have hz := (markRelevel_read hfx).2
    rwa [hz,he' _]
  have ha : markRelevel f ∘ markRelevel g =ᶠ[𝓝 z] id := by
    have h₁ := (isOpen_Ioo.preimage (continuous_level U)).mem_nhds
      (show level U z ∈ Ioo (0:ℝ) 1 by rwa [(markRelevel_read hfx).2])
    have h₂ := (isOpen_Ioo.preimage (hg.continuous.comp (continuous_level U))).mem_nhds hg'
    filter_upwards [h₁,h₂] with y hy hg'y
    exact markRelevel_comp_eq hg'y (he _) hy
  have hc := mfderiv_comp z ((markRelevel_smoothAt hf (hright.symm ▸ hfx)).mdifferentiableAt (by simp))
    ((markRelevel_smoothAt hg hg').mdifferentiableAt (by simp))
  have hh := ha.mfderiv_eq (I := nativeModel) (I' := nativeModel)
  rw [mfderiv_id] at hh
  intro v
  refine ⟨mfderiv nativeModel nativeModel (markRelevel g) z v,?_⟩
  have ht := congrArg (fun L : ShellE →L[ℝ] ShellE => L v) (hc.symm.trans hh)
  change mfderiv nativeModel nativeModel (markRelevel f) (markRelevel g z)
    (mfderiv nativeModel nativeModel (markRelevel g) z v) = v at ht
  rw [hright] at ht
  exact ht

end Poincare4D.H2K
