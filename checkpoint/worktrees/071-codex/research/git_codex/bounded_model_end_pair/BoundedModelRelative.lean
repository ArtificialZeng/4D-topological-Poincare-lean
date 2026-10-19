import BoundedModelAdjunction

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped NNReal
namespace Poincare4D.BoundedModelEndPair
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open PositiveConeGauge PositiveConeCompactCollar EndRoundingSameCut CompactLowerNormalExtension

variable {n k : ℕ} (hk : k≤n) (c ε : ℝ) (hε : 0<ε)
variable (C : Config) (D : ℝ) (hD : 0<D)

theorem boundedModelEndPair_end_iff
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ))) :
    (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1.2=0 ↔ z.1.2=0 := by
  rcases z.2 with hz|hz
  · have hm := congrArg (fun q : (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁ :
        Set (MorseModel n × ℝ)) => q.1.2)
      (boundedModelEndPair_lower hk c ε hε C D hD ⟨z.1,hz⟩)
    change (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1.2 =
      (lowerForward hk c ε hε C D hD 1 ⟨z.1,hz⟩).1.2 at hm
    rw [hm]
    exact lowerForward_end_iff hk c ε hε C D hD 1 ⟨z.1,hz⟩
  · have hm := congrArg (fun q : (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁ :
        Set (MorseModel n × ℝ)) => q.1.2)
      (boundedModelEndPair_cell hk c ε hε C D hD ⟨z.1,hz⟩)
    change (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1.2 =
      (comparisonCell hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos ⟨z.1,hz⟩).2 at hm
    rw [hm]
    exact comparisonCell_end_iff hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos ⟨z.1,hz⟩

theorem boundedModelEndPair_deep_fixed
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)))
    (ht : 0≤z.1.2) (hz : morseNormalForm hk c z.1.1+z.1.2≤c-ε-D/2) :
    (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1=z.1 := by
  have hl : z.1∈lowerCone hk c ε := ⟨ht,by linarith⟩
  have hdepth : D≤lowerDepth hk ε z.1 := by rw [lowerDepth_value hk c ε] at hz; linarith
  have hm := congrArg (fun q : (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁ :
      Set (MorseModel n × ℝ)) => q.1)
    (boundedModelEndPair_lower hk c ε hε C D hD ⟨z.1,hl⟩)
  change (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1 =
    (lowerForward hk c ε hε C D hD 1 ⟨z.1,hl⟩).1 at hm
  rw [hm,lowerForward_deep_fixed hk c ε hε C D hD 1 ⟨z.1,hl⟩ hdepth]

theorem boundedModelEndPair_outer_fixed (z : lowerCone hk c ε)
    (hz : C.outer^2≤energy (lowerToCoordinates hk c ε hε z).2.1) :
    (boundedModelEndPairHomeomorph hk c ε hε C D hD ⟨z.1,Or.inl z.2⟩).1=z.1 := by
  have hm := congrArg (fun q : (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁ :
      Set (MorseModel n × ℝ)) => q.1) (boundedModelEndPair_lower hk c ε hε C D hD z)
  change _=(lowerForward hk c ε hε C D hD 1 z).1 at hm
  rw [hm,lowerForward_outer_fixed hk c ε hε C D hD 1 z hz]

theorem rectangularCap_size_le (z : OriginalCap hk ε C.r₀ C.h) :
    morseNorm n z.1.1^2+2*z.1.2≤2*ε+2*(C.r₀^2+2*C.h) := by
  rw [morseNorm_sq_split hk]
  have hp : ‖posPart hk z.1.1‖^2≤C.r₀^2 :=
    sq_le_sq₀ (norm_nonneg _) C.r₀_pos.le |>.mpr z.2.2.2.1
  have hn := z.2.2.2.2
  have ht := z.2.2.1
  nlinarith only [hp,hn,ht]

theorem halfEllipsoid_size_le (z : halfEllipsoid hk ε C.r₁) :
    morseNorm n z.1.1^2+2*z.1.2≤2*ε+2*C.r₁^2 := by
  rw [morseNorm_sq_split hk]
  have he := z.2.2.1
  have hn := z.2.2.2
  linarith only [he,hn]

include hD in
theorem source_cap_size_lt (z : OriginalCap hk ε C.r₀ C.h) :
    morseNorm n z.1.1^2+2*z.1.2<supportQuadraticBound ε C D := by
  have hc := C.source_lt_outer
  have hs : C.r₀^2+2*C.h<C.outer^2 := by
    have hsr := Real.sq_sqrt (show 0≤C.r₀^2+2*C.h by have hh := C.h_pos; positivity)
    nlinarith [Real.sqrt_nonneg (C.r₀^2+2*C.h),C.outer_pos]
  have hb := rectangularCap_size_le hk ε C z
  dsimp [supportQuadraticBound]
  linarith only [hb,hs,hD]

include hD in
theorem target_cap_size_lt (z : halfEllipsoid hk ε C.r₁) :
    morseNorm n z.1.1^2+2*z.1.2<supportQuadraticBound ε C D := by
  have hs : C.r₁^2<C.outer^2 := by nlinarith [C.target_lt_outer,C.r₁_pos,C.outer_pos]
  have hb := halfEllipsoid_size_le hk ε C z
  dsimp [supportQuadraticBound]
  linarith only [hb,hs,hD]

theorem boundedModelEndPair_moved_size_lt
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)))
    (hm : (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1≠z.1) :
    morseNorm n z.1.1^2+2*z.1.2<supportQuadraticBound ε C D := by
  rcases z.2 with hz|hz
  · have he := congrArg (fun q : (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁ :
        Set (MorseModel n × ℝ)) => q.1) (boundedModelEndPair_lower hk c ε hε C D hD ⟨z.1,hz⟩)
    change (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1 =
      (lowerForward hk c ε hε C D hD 1 ⟨z.1,hz⟩).1 at he
    apply lowerForward_moved_size_lt hk c ε hε C D hD 1 ⟨z.1,hz⟩
    intro hf
    exact hm (he.trans (congrArg Subtype.val hf))
  · exact source_cap_size_lt hk ε C D hD ⟨z.1,hz⟩

theorem boundedModelEndPair_moved_image_size_lt
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)))
    (hm : (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1≠z.1) :
    morseNorm n (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1.1^2+
      2*(boundedModelEndPairHomeomorph hk c ε hε C D hD z).1.2<supportQuadraticBound ε C D := by
  rcases z.2 with hz|hz
  · have he := congrArg (fun q : (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁ :
        Set (MorseModel n × ℝ)) => q.1) (boundedModelEndPair_lower hk c ε hε C D hD ⟨z.1,hz⟩)
    change (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1 =
      (lowerForward hk c ε hε C D hD 1 ⟨z.1,hz⟩).1 at he
    rw [he]
    apply lowerForward_moved_image_size_lt hk c ε hε C D hD 1 ⟨z.1,hz⟩
    intro hf
    exact hm (he.trans (congrArg Subtype.val hf))
  · have he := congrArg (fun q : (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁ :
        Set (MorseModel n × ℝ)) => q.1) (boundedModelEndPair_cell hk c ε hε C D hD ⟨z.1,hz⟩)
    change (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1 =
      comparisonCell hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos ⟨z.1,hz⟩ at he
    rw [he]
    exact target_cap_size_lt hk ε C D hD
      (actualRectangularCapHomeomorph hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos ⟨z.1,hz⟩)

end Poincare4D.BoundedModelEndPair
