import SpatialRateSmooth

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical

namespace Poincare4D.LocalSpatialFieldNormalization

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]

/-- Explicit normalization of the actual supplied spatial seed. It is a
globally defined formula; smoothness and rate -1 are asserted only on the
open neighborhood where the actual rate is nonzero. -/
def normalizedField (F : X×ℝ→ℝ) (V : (z:X×ℝ)→TangentSpace I z.1)
    (z : X×ℝ) : TangentSpace I z.1 :=
  -(spatialRate I F V z)⁻¹ • V z

omit [IsManifold I ∞ X] in
theorem normalizedField_rate
    (F : X×ℝ→ℝ) (V : (z:X×ℝ)→TangentSpace I z.1)
    (z : X×ℝ) (hz : spatialRate I F V z ≠ 0) :
    spatialRate I F (normalizedField I F V) z = -1 := by
  change mfderiv I 𝓘(ℝ,ℝ) (fun x => F (x,z.2)) z.1
    (-(spatialRate I F V z)⁻¹ • V z) = -1
  rw [map_smul]
  change -(spatialRate I F V z)⁻¹ * spatialRate I F V z = -1
  rw [neg_mul,inv_mul_cancel₀ hz]

omit [IsManifold I ∞ X] in
/-- Scaling preserves height tangency by actual linearity of the height
differential. Smoothness of height is not needed for this stronger algebraic
statement; smooth heights are covered in particular. -/
theorem normalizedField_height_zero
    (F : X×ℝ→ℝ) (V : (z:X×ℝ)→TangentSpace I z.1)
    (height : X→ℝ) (z : X×ℝ)
    (hz : (mfderiv I 𝓘(ℝ,ℝ) height z.1 (V z) : ℝ)=0) :
    (mfderiv I 𝓘(ℝ,ℝ) height z.1 (normalizedField I F V z) : ℝ)=0 := by
  change mfderiv I 𝓘(ℝ,ℝ) height z.1 (-(spatialRate I F V z)⁻¹ • V z)=0
  rw [map_smul,hz,smul_zero]

theorem normalizedField_smoothOn
    (F : X×ℝ→ℝ)
    (hF : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F)
    (V : (z:X×ℝ)→TangentSpace I z.1) (O : Set (X×ℝ))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) I.tangent ∞
      (fun z => (⟨z.1,V z⟩ : TangentBundle I X)) O)
    (hr : ∀ z ∈ O, spatialRate I F V z ≠ 0) :
    ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) I.tangent ∞
      (fun z => (⟨z.1,normalizedField I F V z⟩ : TangentBundle I X)) O := by
  have ha := ((spatialRate_smoothOn I F hF V O hV).inv₀ hr).neg
  have hL := horizontal_lift_smoothOn I V O hV
  have hM := ha.smul_section hL
  exact spatial_projection_smoothOn I (fun z => -(spatialRate I F V z)⁻¹ • (V z,0)) O hM

/-- A nonzero rate only at the original basepoint suffices. Its entire
nonzero neighborhood is actually produced by smoothness/continuity; no
global nonzero-rate or boundaryless-manifold hypothesis is introduced. -/
theorem exists_local_normalization
    (F : X×ℝ→ℝ)
    (hF : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F)
    (V : (z:X×ℝ)→TangentSpace I z.1) (O : Set (X×ℝ)) (hO : IsOpen O)
    (hV : ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) I.tangent ∞
      (fun z => (⟨z.1,V z⟩ : TangentBundle I X)) O)
    (z₀ : X×ℝ) (hz₀ : z₀∈O) (hr₀ : spatialRate I F V z₀≠0) :
    ∃ O' : Set (X×ℝ), z₀∈O' ∧ IsOpen O' ∧ O'⊆O ∧
      ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) I.tangent ∞
        (fun z => (⟨z.1,normalizedField I F V z⟩ : TangentBundle I X)) O' ∧
      ∀ z∈O', spatialRate I F (normalizedField I F V) z = -1 := by
  let O' : Set (X×ℝ) := O ∩ (spatialRate I F V) ⁻¹' ({0}ᶜ : Set ℝ)
  have hsub : O'⊆O := inter_subset_left
  have hnonzero : ∀ z∈O', spatialRate I F V z≠0 := fun z hz => hz.2
  have hrate := spatialRate_smoothOn I F hF V O hV
  refine ⟨O',⟨hz₀,hr₀⟩,
    hrate.continuousOn.isOpen_inter_preimage hO isClosed_singleton.isOpen_compl,
    hsub,normalizedField_smoothOn I F hF V O' (hV.mono hsub) hnonzero,?_⟩
  exact fun z hz => normalizedField_rate I F V z (hnonzero z hz)

omit [IsManifold I ∞ X] in
/-- The preserved boundary set B is arbitrary and need not be open or a
manifold. Restriction from O to any produced O' retains height tangency. -/
theorem normalizedField_height_zero_on
    (F : X×ℝ→ℝ) (V : (z:X×ℝ)→TangentSpace I z.1)
    (height : X→ℝ) (O O' B : Set (X×ℝ)) (hsub : O'⊆O)
    (ht : ∀ z∈O∩B, (mfderiv I 𝓘(ℝ,ℝ) height z.1 (V z) : ℝ)=0) :
    ∀ z∈O'∩B, (mfderiv I 𝓘(ℝ,ℝ) height z.1 (normalizedField I F V z) : ℝ)=0 := by
  intro z hz
  exact normalizedField_height_zero I F V height z (ht z ⟨hsub hz.1,hz.2⟩)

/-- Direct product-tangent consumer: the normalized field is jointly smooth
on the produced neighborhood with exactly zero time component. -/
theorem exists_local_horizontal_normalization
    (F : X×ℝ→ℝ)
    (hF : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F)
    (V : (z:X×ℝ)→TangentSpace I z.1) (O : Set (X×ℝ)) (hO : IsOpen O)
    (hV : ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) I.tangent ∞
      (fun z => (⟨z.1,V z⟩ : TangentBundle I X)) O)
    (z₀ : X×ℝ) (hz₀ : z₀∈O) (hr₀ : spatialRate I F V z₀≠0) :
    ∃ O' : Set (X×ℝ), z₀∈O' ∧ IsOpen O' ∧ O'⊆O ∧
      ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)).tangent ∞
        (fun z => (⟨z,(normalizedField I F V z,0)⟩ :
          TangentBundle (I.prod 𝓘(ℝ,ℝ)) (X×ℝ))) O' ∧
      ∀ z∈O', spatialRate I F (normalizedField I F V) z = -1 := by
  obtain ⟨O',hz',hO',hsub,hW,hr⟩ := exists_local_normalization I F hF V O hO hV z₀ hz₀ hr₀
  exact ⟨O',hz',hO',hsub,horizontal_lift_smoothOn I (normalizedField I F V) O' hW,hr⟩

end Poincare4D.LocalSpatialFieldNormalization
