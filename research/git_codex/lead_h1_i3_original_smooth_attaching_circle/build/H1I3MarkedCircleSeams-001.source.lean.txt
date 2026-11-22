import H1I3MarkedCircleReads

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingCircle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

abbrev actualAngular := angularRead E.improved.lower K.upper
abbrev actualCircle := circleRead E.improved.lower K.upper

/-- Across the period cut, the reversed upper read and forward lower read
are the same signed left native tip germ at the same speed. -/
theorem left_signed_seam {θ : ℝ} (hθ : θ ∈ Ioo (-T.ε/4) (T.ε/4)) :
    actualAngular E K θ = tipGerm T.leftBox T.leftTangent true (θ/T.ε) := by
  have hp := T.ε_pos
  have hs := T.ε_small
  have hθ₀ : -T.ε/4 < θ := hθ.1
  have hθ₁ : θ < T.ε/4 := hθ.2
  by_cases h : 0 ≤ θ
  · let t : I := ⟨2*θ,⟨by linarith,by linarith⟩⟩
    have ht : (t:ℝ) ≤ 3*T.ε/4 := by change 2*θ ≤ _; linarith
    have he : lowerPhase t = θ := by unfold lowerPhase; change 2*θ/2 = θ; ring
    rw [← he,actualAngular,angularRead_lower,E.improved.left_tip t ht]
    congr 1
    simp only [insertedTipTime,tipSigned,ite_true]
    change (2*θ)/(2*T.ε) = (lowerPhase t)/T.ε
    rw [he]
    ring
  · let t : I := ⟨-2*θ,⟨by linarith,by linarith⟩⟩
    have ht : (t:ℝ) ≤ 3*T.ε/4 := by change -2*θ ≤ _; linarith
    have he : upperPhase t = θ+1 := by unfold upperPhase; change 1-(-2*θ)/2 = θ+1; ring
    have hread : actualAngular E K θ = K.upper t := by
      rw [actualAngular,← angularRead_periodic E.improved.lower K.upper θ,← he,angularRead_upper]
    rw [hread,K.left_tip t ht]
    congr 1
    simp only [insertedTipTime,tipSigned,ite_true,Bool.false_eq_true,ite_false]
    change -((-2*θ)/(2*T.ε)) = θ/T.ε
    ring

/-- At the second mark, the reversed lower tip read and reversed upper
path have identical signed right coordinates across the seam. -/
theorem right_signed_seam {θ : ℝ} (hθ : θ ∈ Ioo (1/2-T.ε/4) (1/2+T.ε/4)) :
    actualAngular E K θ = tipGerm T.rightBox T.rightTangent false ((θ-1/2)/T.ε) := by
  have hp := T.ε_pos
  have hs := T.ε_small
  have hθ₀ : 1/2-T.ε/4 < θ := hθ.1
  have hθ₁ : θ < 1/2+T.ε/4 := hθ.2
  by_cases h : θ ≤ 1/2
  · let t : I := ⟨1-2*θ,⟨by linarith,by linarith⟩⟩
    have ht : (t:ℝ) ≤ 3*T.ε/4 := by change 1-2*θ ≤ _; linarith
    have he : lowerPhase (unitInterval.symm t) = θ := by
      unfold lowerPhase
      rw [unitInterval.coe_symm_eq]
      change (1-(1-2*θ))/2 = θ
      ring
    have hread : actualAngular E K θ = E.improved.lower.symm t := by
      rw [actualAngular,← he,angularRead_lower]
      rfl
    rw [hread,E.improved.right_tip t ht]
    congr 1
    simp only [insertedTipTime,tipSigned,ite_true,Bool.false_eq_true,ite_false]
    change -((1-2*θ)/(2*T.ε)) = (θ-1/2)/T.ε
    ring
  · let t : I := ⟨2*θ-1,⟨by linarith,by linarith⟩⟩
    have ht : (t:ℝ) ≤ 3*T.ε/4 := by change 2*θ-1 ≤ _; linarith
    have he : upperPhase (unitInterval.symm t) = θ := by
      unfold upperPhase
      rw [unitInterval.coe_symm_eq]
      change 1-(1-(2*θ-1))/2 = θ
      ring
    have hread : actualAngular E K θ = K.upper.symm t := by
      rw [actualAngular,← he,angularRead_upper]
      rfl
    rw [hread,K.right_tip t ht]
    congr 1
    simp only [insertedTipTime,tipSigned,Bool.false_eq_true,ite_false,neg_neg]
    change (2*θ-1)/(2*T.ε) = (θ-1/2)/T.ε
    ring

def AngularRegular (f : ℝ → W U) (θ : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ) nativeModel ∞ f θ ∧ mfderiv 𝓘(ℝ) nativeModel f θ 1 ≠ 0

theorem angular_left_regular {θ : ℝ} (hθ : θ ∈ Ioo (-T.ε/4) (T.ε/4)) :
    AngularRegular (actualAngular E K) θ := by
  let d := 1/T.ε
  have hd : 0 < d := one_div_pos.mpr T.ε_pos
  have he (v : ℝ) : v/T.ε = 0+d*v := by dsimp [d]; ring
  have hm : 0+d*θ ∈ Ioo (-2) 2 := by
    rw [← he]
    exact ⟨(lt_div_iff₀ T.ε_pos).mpr (by linarith [hθ.1,T.ε_pos]),
      (div_lt_iff₀ T.ε_pos).mpr (by linarith [hθ.2,T.ε_pos])⟩
  refine regular_affine_germ hd.ne'
    (T.left_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hm)) (T.left_regular _ hm) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with v hv
  rw [left_signed_seam E K hv,he]

theorem angular_right_regular {θ : ℝ} (hθ : θ ∈ Ioo (1/2-T.ε/4) (1/2+T.ε/4)) :
    AngularRegular (actualAngular E K) θ := by
  let c := -(1/2)/T.ε
  let d := 1/T.ε
  have hd : 0 < d := one_div_pos.mpr T.ε_pos
  have he (v : ℝ) : (v-1/2)/T.ε = c+d*v := by dsimp [c,d]; ring
  have hm : c+d*θ ∈ Ioo (-2) 2 := by
    rw [← he]
    exact ⟨(lt_div_iff₀ T.ε_pos).mpr (by linarith [hθ.1,T.ε_pos]),
      (div_lt_iff₀ T.ε_pos).mpr (by linarith [hθ.2,T.ε_pos])⟩
  refine regular_affine_germ hd.ne'
    (T.right_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hm)) (T.right_regular _ hm) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with v hv
  rw [right_signed_seam E K hv,he]

theorem angular_lower_regular {θ : ℝ} (hθ : θ ∈ Ioo 0 (1/2)) :
    AngularRegular (actualAngular E K) θ := by
  have ht : 0+(2:ℝ)*θ ∈ T.lowerOpenInterval :=
    T.lowerOpenInterval_contains ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
  have ho : IsOpen T.lowerOpenInterval := isOpen_Ioo
  refine regular_affine_germ (show (2:ℝ) ≠ 0 by norm_num)
    (E.improved.real_read_smooth.contMDiffAt (ho.mem_nhds ht)) (E.improved.real_read_regular _ ht) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with v hv
  let t : I := ⟨2*v,⟨by linarith [hv.1],by linarith [hv.2]⟩⟩
  have h : lowerPhase t = v := by unfold lowerPhase; change 2*v/2=v; ring
  have he := angularRead_lower E.improved.lower K.upper t
  rw [h] at he
  rw [zero_add]
  exact he.trans (E.improved.real_read_path t).symm

theorem angular_upper_regular {θ : ℝ} (hθ : θ ∈ Ioo (1/2) 1) :
    AngularRegular (actualAngular E K) θ := by
  refine regular_affine_germ (show (-2:ℝ) ≠ 0 by norm_num)
    K.smooth.contMDiffAt (K.regular (2+(-2)*θ)) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with v hv
  let t : I := ⟨2+(-2)*v,⟨by linarith [hv.2],by linarith [hv.1]⟩⟩
  have h : upperPhase t = v := by unfold upperPhase; change 1-(2+(-2)*v)/2=v; ring
  have he := angularRead_upper E.improved.lower K.upper t
  rw [h] at he
  exact he.trans (K.real_path t).symm

theorem angular_regular (θ : ℝ) : AngularRegular (actualAngular E K) θ := by
  obtain ⟨t,ht,hrep⟩ := circle_representative (circleParam θ)
  have h : AngularRegular (actualAngular E K) (t:ℝ) := by
    by_cases h₀ : (t:ℝ) = 0
    · apply angular_left_regular
      rw [h₀]
      exact ⟨by linarith [T.ε_pos],by linarith [T.ε_pos]⟩
    by_cases hh : (t:ℝ) = 1/2
    · apply angular_right_regular
      rw [hh]
      exact ⟨by linarith [T.ε_pos],by linarith [T.ε_pos]⟩
    by_cases hl : (t:ℝ) < 1/2
    · exact angular_lower_regular E K ⟨lt_of_le_of_ne t.property.1 (Ne.symm h₀),hl⟩
    · exact angular_upper_regular E K ⟨lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hh),ht⟩
  let c := (t:ℝ)-θ
  have hc : c+1*θ = (t:ℝ) := by dsimp [c]; ring
  refine regular_affine_germ (one_ne_zero : (1:ℝ) ≠ 0)
    (hc.symm ▸ h.1) (hc.symm ▸ h.2) ?_
  apply Filter.Eventually.of_forall
  intro v
  apply periodicPath_circle_fiber
  have he := circleParam_translate hrep.symm v
  convert he.symm using 1
  congr 1
  dsimp [c]
  ring

theorem angular_smooth : ContMDiff 𝓘(ℝ) nativeModel ∞ (actualAngular E K) :=
  fun θ => (angular_regular E K θ).1

end Poincare4D.H1.Handle.I3AttachingCircle
