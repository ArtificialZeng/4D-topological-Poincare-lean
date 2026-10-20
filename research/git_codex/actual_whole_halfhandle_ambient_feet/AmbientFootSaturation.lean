import NativeTimeDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualWholeHalfhandleAmbientFeet
open NativeArcNormalLift RetainedClosedComponents

/-- A compact whole foot with strictly negative time derivative has an actual
retained outer halfspace neighborhood. Retention uses an actual old anchor
and a connected raw-superlevel segment, not raw membership alone. -/
theorem exists_negative_ambient_foot
    {X : Type*} [TopologicalSpace X] {φ : ArcEndParameters → X} {g : X → ℝ}
    {O : Set ArcEndParameters} (hO : IsOpen O) (hφ : ContinuousOn φ O)
    (hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞ (fun z => g (φ z)) O)
    (r c a : ℝ) (hfoot : ∀ y : FootParameters r, footAmbient c y ∈ O)
    (hheight : ∀ y : FootParameters r, g (φ (footAmbient c y)) = a)
    (hanchor : ∀ y : FootParameters r, φ (footAmbient c y) ∈ retained {x | a ≤ g x})
    (hderiv : ∀ y : FootParameters r,
      timeDerivative (fun z => g (φ z)) (footAmbient c y) < 0) :
    ∃ η : ℝ, 0 < η ∧ η < (1 : ℝ) / 4 ∧
      ∀ t, |t-c| ≤ η → ∀ y : FootParameters r,
        footAmbient t y ∈ O ∧ (φ (footAmbient t y) ∈ retained {x | a ≤ g x} ↔ t ≤ c) := by
  let D := timeDerivative (fun z => g (φ z))
  have hD : ContinuousOn D O := timeDerivative_continuousOn hO hf
  have hW : IsOpen (O ∩ D ⁻¹' Iio (0 : ℝ)) := hD.isOpen_inter_preimage hO isOpen_Iio
  obtain ⟨η, hη, hηsmall, hall⟩ := exists_uniform_foot_source hW r c
    (fun y => ⟨hfoot y, hderiv y⟩)
  refine ⟨η, hη, hηsmall, ?_⟩
  intro t ht y
  let ψ : ℝ → X := fun u => φ (footAmbient u y)
  let f : ℝ → ℝ := fun u => g (ψ u)
  let Jbig : Set ℝ := Icc (c-η) (c+η)
  have hb (u : ℝ) (hu : u ∈ Jbig) : |u-c| ≤ η :=
    abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hDiff (u : ℝ) (hu : u ∈ Jbig) : ContDiffAt ℝ ∞ f u :=
    realTimeSlice_contDiffAt hO hf (hall u (hb u hu) y).1
  have hfc : ContinuousOn f Jbig := fun u hu => (hDiff u hu).continuousAt.continuousWithinAt
  have horder : StrictAntiOn f Jbig := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (c-η) (c+η)) hfc
    intro u hu
    exact (hall u (hb u (interior_subset hu)) y).2
  have hcI : c ∈ Jbig := ⟨by linarith, by linarith⟩
  have htI : t ∈ Jbig := ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have hraw (u : ℝ) (hu : u ∈ Jbig) : a ≤ f u ↔ u ≤ c := by
    have hh : f c = a := hheight y
    simpa only [hh] using horder.le_iff_ge hcI hu
  have hψc : ContinuousOn ψ Jbig := hφ.comp
    (by unfold footAmbient; fun_prop) (fun u hu => (hall u (hb u hu) y).1)
  refine ⟨(hall t ht y).1, ?_⟩
  constructor
  · intro hx
    exact (hraw t htI).mp hx.1
  · intro houter
    let J : Set ℝ := Icc t c
    have hJsub : J ⊆ Jbig := by
      intro u hu
      constructor <;> linarith [hu.1, hu.2, htI.1, htI.2]
    have hpre : IsPreconnected (ψ '' J) := isPreconnected_Icc.image ψ (hψc.mono hJsub)
    have hsub : ψ '' J ⊆ {x | a ≤ g x} := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hraw u (hJsub hu)).mpr hu.2
    have hci : ψ c ∈ ψ '' J := ⟨c, ⟨houter, le_rfl⟩, rfl⟩
    have hti : ψ t ∈ ψ '' J := ⟨t, ⟨le_rfl, houter⟩, rfl⟩
    exact component_subset_retained (hanchor y)
      (hpre.subset_connectedComponentIn hci hsub hti)

/-- A compact whole foot with strictly positive time derivative has an actual
retained outer halfspace neighborhood. Retention uses an actual old anchor
and a connected raw-superlevel segment, not raw membership alone. -/
theorem exists_positive_ambient_foot
    {X : Type*} [TopologicalSpace X] {φ : ArcEndParameters → X} {g : X → ℝ}
    {O : Set ArcEndParameters} (hO : IsOpen O) (hφ : ContinuousOn φ O)
    (hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞ (fun z => g (φ z)) O)
    (r c a : ℝ) (hfoot : ∀ y : FootParameters r, footAmbient c y ∈ O)
    (hheight : ∀ y : FootParameters r, g (φ (footAmbient c y)) = a)
    (hanchor : ∀ y : FootParameters r, φ (footAmbient c y) ∈ retained {x | a ≤ g x})
    (hderiv : ∀ y : FootParameters r,
      0 < timeDerivative (fun z => g (φ z)) (footAmbient c y)) :
    ∃ η : ℝ, 0 < η ∧ η < (1 : ℝ) / 4 ∧
      ∀ t, |t-c| ≤ η → ∀ y : FootParameters r,
        footAmbient t y ∈ O ∧ (φ (footAmbient t y) ∈ retained {x | a ≤ g x} ↔ c ≤ t) := by
  let D := timeDerivative (fun z => g (φ z))
  have hD : ContinuousOn D O := timeDerivative_continuousOn hO hf
  have hW : IsOpen (O ∩ D ⁻¹' Ioi (0 : ℝ)) := hD.isOpen_inter_preimage hO isOpen_Ioi
  obtain ⟨η, hη, hηsmall, hall⟩ := exists_uniform_foot_source hW r c
    (fun y => ⟨hfoot y, hderiv y⟩)
  refine ⟨η, hη, hηsmall, ?_⟩
  intro t ht y
  let ψ : ℝ → X := fun u => φ (footAmbient u y)
  let f : ℝ → ℝ := fun u => g (ψ u)
  let Jbig : Set ℝ := Icc (c-η) (c+η)
  have hb (u : ℝ) (hu : u ∈ Jbig) : |u-c| ≤ η :=
    abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hDiff (u : ℝ) (hu : u ∈ Jbig) : ContDiffAt ℝ ∞ f u :=
    realTimeSlice_contDiffAt hO hf (hall u (hb u hu) y).1
  have hfc : ContinuousOn f Jbig := fun u hu => (hDiff u hu).continuousAt.continuousWithinAt
  have horder : StrictMonoOn f Jbig := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (c-η) (c+η)) hfc
    intro u hu
    exact (hall u (hb u (interior_subset hu)) y).2
  have hcI : c ∈ Jbig := ⟨by linarith, by linarith⟩
  have htI : t ∈ Jbig := ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have hraw (u : ℝ) (hu : u ∈ Jbig) : a ≤ f u ↔ c ≤ u := by
    have hh : f c = a := hheight y
    simpa only [hh] using horder.le_iff_le hcI hu
  have hψc : ContinuousOn ψ Jbig := hφ.comp
    (by unfold footAmbient; fun_prop) (fun u hu => (hall u (hb u hu) y).1)
  refine ⟨(hall t ht y).1, ?_⟩
  constructor
  · intro hx
    exact (hraw t htI).mp hx.1
  · intro houter
    let J : Set ℝ := Icc c t
    have hJsub : J ⊆ Jbig := by
      intro u hu
      constructor <;> linarith [hu.1, hu.2, htI.1, htI.2]
    have hpre : IsPreconnected (ψ '' J) := isPreconnected_Icc.image ψ (hψc.mono hJsub)
    have hsub : ψ '' J ⊆ {x | a ≤ g x} := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hraw u (hJsub hu)).mpr hu.1
    have hci : ψ c ∈ ψ '' J := ⟨c, ⟨le_rfl, houter⟩, rfl⟩
    have hti : ψ t ∈ ψ '' J := ⟨t, ⟨houter, le_rfl⟩, rfl⟩
    exact component_subset_retained (hanchor y)
      (hpre.subset_connectedComponentIn hci hsub hti)

end Poincare4D.ActualWholeHalfhandleAmbientFeet
