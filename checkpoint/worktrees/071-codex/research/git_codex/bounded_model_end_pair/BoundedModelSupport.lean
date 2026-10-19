import BoundedInitialComparison

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
namespace Poincare4D.BoundedModelEndPair
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open PositiveConeGauge PositiveConeCompactCollar EndRoundingSameCut CompactLowerNormalExtension
open EndLocalRounding

variable {n k : ℕ} (hk : k≤n) (c ε : ℝ) (hε : 0<ε)
variable (C : Config) (D : ℝ) (hD : 0<D)

/-- Restriction of the produced end-pair map to the entire original time-zero
closed face, not just the interior of that face. -/
def boundedModelEndFaceHomeomorph :
    {z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)) //
      z.1.2=0} ≃ₜ
    {z : (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁ : Set (MorseModel n × ℝ)) //
      z.1.2=0} :=
  (boundedModelEndPairHomeomorph hk c ε hε C D hD).subtype fun z =>
    (boundedModelEndPair_end_iff hk c ε hε C D hD z).symm

def boundedModelDisplacement
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ))) :
    MorseModel n × ℝ :=
  ((boundedModelEndPairHomeomorph hk c ε hε C D hD z).1.1-z.1.1,
    (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1.2-z.1.2)

include hε in
theorem originalUnion_isClosed :
    IsClosed (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)) :=
  (isClosed_lowerCone hk c ε).union
    (isCompact_rectangularCap hk ε hε C.r₀ C.h C.r₀_pos C.h_pos).isClosed

include hε in
theorem originalUnion_compact_region (B : ℝ) :
    IsCompact ((Subtype.val :
      (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)) →
        MorseModel n × ℝ) ⁻¹' endRegion n (Real.sqrt B)) :=
  (IsClosed.isClosedEmbedding_subtypeVal (originalUnion_isClosed hk c ε hε C)).isCompact_preimage
    (endRegion_isCompact n _ (Real.sqrt_nonneg _))

theorem boundedModelDisplacement_tsupport_subset :
    tsupport (boundedModelDisplacement hk c ε hε C D hD) ⊆
      (Subtype.val :
        (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)) →
          MorseModel n × ℝ) ⁻¹' endRegion n (Real.sqrt (supportQuadraticBound ε C D)) := by
  have hK := originalUnion_compact_region hk c ε hε C (supportQuadraticBound ε C D)
  apply closure_minimal _ hK.isClosed
  intro z hz
  have hm : (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1≠z.1 := by
    intro heq
    exact hz (by simp [boundedModelDisplacement,heq])
  have hs := boundedModelEndPair_moved_size_lt hk c ε hε C D hD z hm
  change 0≤z.1.2 ∧ morseNorm n z.1.1^2+2*z.1.2≤Real.sqrt (supportQuadraticBound ε C D)^2
  rw [Real.sq_sqrt (supportQuadraticBound_pos ε hε C D hD).le]
  have ht : 0≤z.1.2 := by rcases z.2 with h|h; exact h.1; exact h.1
  exact ⟨ht,hs.le⟩

theorem boundedModelDisplacement_hasCompactSupport :
    HasCompactSupport (boundedModelDisplacement hk c ε hε C D hD) :=
  (originalUnion_compact_region hk c ε hε C (supportQuadraticBound ε C D)).of_isClosed_subset
    isClosed_closure (boundedModelDisplacement_tsupport_subset hk c ε hε C D hD)

variable (δ R₀ R₁ : ℝ) (hδ : 0<δ) (hδr : δ<C.r₁^2)
variable (hRR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(C.r₁^2+2*ε+δ)≤R₀^2)

def boundedModelInitialEndFaceHomeomorph :
    {z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)) //
      z.1.2=0} ≃ₜ
    {z : initialCone hk c ε C.r₁ δ R₀ R₁ // z.1.2=0} :=
  (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig).subtype
    fun z => (boundedModelInitial_end_iff hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).symm

include hδ hδr in
theorem coneRound_quadratic_le (z : MorseModel n × ℝ) (ht : 0≤z.2) :
    morseNorm n (coneRound hk ε C.r₁ δ z).1^2+2*(coneRound hk ε C.r₁ δ z).2≤
      morseNorm n z.1^2+2*z.2 := by
  rw [morseNorm_sq_split hk,morseNorm_sq_split hk]
  change ‖posPart hk (modelSharpUnionRound hk ε C.r₁ δ z.1)‖^2+
    ‖negPart hk (modelSharpUnionRound hk ε C.r₁ δ z.1)‖^2+
      2*(capRatio hk ε C.r₁ δ z.1*z.2)≤_
  rw [modelSharpUnionRound_posPart_norm_sq hk ε C.r₁ δ hδ hδr,
    modelSharpUnionRound_negPart]
  change capRatio hk ε C.r₁ δ z.1 * ‖posPart hk z.1‖^2+‖negPart hk z.1‖^2+
    2*(capRatio hk ε C.r₁ δ z.1*z.2)≤_
  have hr := capRatio_le_one hk ε C.r₁ δ hδ hδr z.1
  nlinarith [sq_nonneg ‖posPart hk z.1‖,
    mul_nonneg (sub_nonneg.mpr hr) (show 0≤‖posPart hk z.1‖^2+2*z.2 by positivity)]

include hδ in
theorem coneRound_moved_sharp_size_lt (z : sharpCone hk ε C.r₁)
    (hm : coneRound hk ε C.r₁ δ z.1≠z.1) :
    morseNorm n z.1.1^2+2*z.1.2 < 2*ε+2*C.r₁^2+2*δ := by
  have hn : ‖negPart hk z.1.1‖^2<C.r₁^2+2*ε+δ :=
    lt_of_not_ge (fun h => hm (coneRound_eq_self_of_large hk ε C.r₁ δ hδ h))
  have he : ‖posPart hk z.1.1‖^2+2*z.1.2≤C.r₁^2+δ := by
    have hb : modelSharpUnionBound ε C.r₁ (‖negPart hk z.1.1‖^2)≤C.r₁^2+δ := by
      apply max_le
      · linarith only [hδ]
      · linarith only [hn]
    exact z.2.2.trans hb
  rw [morseNorm_sq_split hk]
  linarith only [hn,he]

/-- The maximum keeps the lower-collar and cone-rounding bounds separate.
The second term is controlled by the existing original `hbig` radius bound. -/
def initialQuadraticBound : ℝ :=
  max (supportQuadraticBound ε C D) (2*ε+2*C.r₁^2+2*δ)

theorem boundedModelInitial_moved_size_lt
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)))
    (hm : (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).1≠z.1) :
    morseNorm n z.1.1^2+2*z.1.2 < initialQuadraticBound ε C D δ := by
  by_cases hp : (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1≠z.1
  · have hb := boundedModelEndPair_moved_size_lt hk c ε hε C D hD z hp
    exact hb.trans_le (le_max_left _ _)
  · have he := not_ne_iff.mp hp
    have hsharp : z.1∈sharpCone hk ε C.r₁ := by
      rw [←he,←lower_union_halfEllipsoid hk c ε C.r₁]
      exact (boundedModelEndPairHomeomorph hk c ε hε C D hD z).2
    have hb := coneRound_moved_sharp_size_lt hk ε C δ hδ ⟨z.1,hsharp⟩ (by
      intro hr
      exact hm (by rw [boundedModelInitial_apply,he,hr]))
    exact hb.trans_le (le_max_right _ _)

theorem boundedModelInitial_moved_image_size_lt
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)))
    (hm : (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).1≠z.1) :
    morseNorm n (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).1.1^2+
      2*(boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).1.2 <
        initialQuadraticBound ε C D δ := by
  let q := boundedModelEndPairHomeomorph hk c ε hε C D hD z
  have ht : 0≤q.1.2 := by rcases q.2 with h|h; exact h.1; exact h.1
  have hle := coneRound_quadratic_le hk ε C δ hδ hδr q.1 ht
  rw [boundedModelInitial_apply]
  change morseNorm n (coneRound hk ε C.r₁ δ q.1).1^2+
    2*(coneRound hk ε C.r₁ δ q.1).2 < _
  by_cases hp : q.1≠z.1
  · have hb := boundedModelEndPair_moved_image_size_lt hk c ε hε C D hD z hp
    change morseNorm n q.1.1^2+2*q.1.2<_ at hb
    exact hle.trans_lt (hb.trans_le (le_max_left _ _))
  · have he : q.1=z.1 := not_ne_iff.mp hp
    rw [he] at hle ⊢
    exact hle.trans_lt (boundedModelInitial_moved_size_lt hk c ε hε C D hD δ R₀ R₁
      hδ hδr hRR hR₀ hbig z hm)

def boundedInitialDisplacement
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ))) :
    MorseModel n × ℝ :=
  ((boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).1.1-z.1.1,
    (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).1.2-z.1.2)

theorem boundedInitialDisplacement_tsupport_subset :
    tsupport (boundedInitialDisplacement hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig) ⊆
      (Subtype.val :
        (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)) →
          MorseModel n × ℝ) ⁻¹' endRegion n (Real.sqrt (initialQuadraticBound ε C D δ)) := by
  have hK := originalUnion_compact_region hk c ε hε C (initialQuadraticBound ε C D δ)
  apply closure_minimal _ hK.isClosed
  intro z hz
  have hm : (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).1≠z.1 := by
    intro heq
    exact hz (by simp [boundedInitialDisplacement,heq])
  have hs := boundedModelInitial_moved_size_lt hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z hm
  change 0≤z.1.2 ∧ morseNorm n z.1.1^2+2*z.1.2≤Real.sqrt (initialQuadraticBound ε C D δ)^2
  have hb : 0 ≤ initialQuadraticBound ε C D δ :=
    (supportQuadraticBound_pos ε hε C D hD).le.trans (le_max_left _ _)
  rw [Real.sq_sqrt hb]
  have ht : 0≤z.1.2 := by rcases z.2 with h|h; exact h.1; exact h.1
  exact ⟨ht,hs.le⟩

theorem boundedInitialDisplacement_hasCompactSupport :
    HasCompactSupport
      (boundedInitialDisplacement hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig) :=
  (originalUnion_compact_region hk c ε hε C (initialQuadraticBound ε C D δ)).of_isClosed_subset
    isClosed_closure
    (boundedInitialDisplacement_tsupport_subset hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig)

end Poincare4D.BoundedModelEndPair
