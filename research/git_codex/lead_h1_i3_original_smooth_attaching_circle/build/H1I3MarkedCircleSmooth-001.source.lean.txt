import H1I3MarkedCircleSeams
import Mathlib.Analysis.Calculus.LocalExtr.Basic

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

theorem actualCircle_smooth : ContMDiff 𝓘(ℝ) nativeModel ∞ (actualCircle E K) :=
  AddCircle.isLocalDiffeomorph_coe.contMDiff_of_comp_of_surjective
    QuotientAddGroup.mk_surjective (angular_smooth E K)

theorem actualCircle_derivative_injective (z : Circle1) :
    Injective (mfderiv 𝓘(ℝ) nativeModel (actualCircle E K) z) := by
  obtain ⟨t,_,e⟩ := circle_representative z
  have h : mfderiv 𝓘(ℝ) nativeModel (actualCircle E K) z (AddCircle.parameterTangent z) ≠ 0 := by
    rw [← e]
    exact ((AddCircle.mfderiv_comp_coe
      ((actualCircle_smooth E K).mdifferentiableAt (by simp) (x := circleParam t))) ▸
      (angular_regular E K (t:ℝ)).2)
  intro v w
  obtain ⟨a,rfl⟩ := AddCircle.exists_smul_parameterTangent z v
  obtain ⟨b,rfl⟩ := AddCircle.exists_smul_parameterTangent z w
  rw [map_smul,map_smul]
  intro e
  rw [(smul_left_injective ℝ h) e]

theorem actualCircle_embedding : IsEmbedding (actualCircle E K) :=
  circleRead_embedding _ _ E.full_embedding.injective K.embedded.injective
    (K.same_full_lower_intersection E)

theorem actualCircle_start : actualCircle E K (circleParam 0) = p := by
  have e := circleRead_lower E.improved.lower K.upper 0
  have hz : lowerPhase (0:I) = (0:ℝ) := by change (0:ℝ)/2 = 0; simp
  change circleRead E.improved.lower K.upper (circleParam 0) = p
  rw [← hz]
  exact e.trans E.improved.lower.source

theorem actualCircle_half : actualCircle E K (circleParam (1/2)) = q := by
  have e := circleRead_lower E.improved.lower K.upper 1
  exact e.trans E.improved.lower.target

theorem actualCircle_band (z : Circle1) : actualCircle E K z ∈ H1.band R m b := by
  have h : actualCircle E K z ∈ range (actualCircle E K) := mem_range_self z
  rw [circleRead_range] at h
  rcases h with ⟨t,e⟩ | ⟨t,e⟩
  · exact e ▸ (E.improved.lower_in_strict_band t).2
  · exact e ▸ (K.upper_side_band t).2

theorem actualCircle_on_side : range (actualCircle E K) ∩ sideSet U s = range K.upper := by
  rw [circleRead_range]
  ext z
  constructor
  · rintro ⟨⟨t,rfl⟩ | hu,hs⟩
    · by_cases h0 : t = 0
      · subst t
        exact ⟨0,K.upper.source.trans E.improved.lower.source.symm⟩
      by_cases h1 : t = 1
      · subst t
        exact ⟨1,K.upper.target.trans E.improved.lower.target.symm⟩
      exact False.elim (Set.disjoint_left.mp (interiorStratum_disjoint_side s)
        (E.improved.lower_nonendpoint_interior t h0 h1) hs)
    · exact hu
  · rintro ⟨t,rfl⟩
    exact ⟨Or.inr ⟨t,rfl⟩,(K.upper_side_band t).1⟩

theorem left_seam_depth {θ : ℝ} (hθ : θ ∈ Ioo (-T.ε/4) (T.ε/4)) :
    sideDepth U s (actualAngular E K θ) =
      (T.leftBox.depth/2)*Real.smoothTransition (θ/T.ε) := by
  rw [left_signed_seam E K hθ]
  have ht : θ/T.ε ∈ Ioo (-2) 2 :=
    ⟨(lt_div_iff₀ T.ε_pos).mpr (by linarith [hθ.1,T.ε_pos]),
      (div_lt_iff₀ T.ε_pos).mpr (by linarith [hθ.2,T.ε_pos])⟩
  exact tipGerm_depth T.leftBox T.left_norm true (abs_lt.mpr ht)

theorem right_seam_depth {θ : ℝ} (hθ : θ ∈ Ioo (1/2-T.ε/4) (1/2+T.ε/4)) :
    sideDepth U s (actualAngular E K θ) =
      (T.rightBox.depth/2)*Real.smoothTransition (-((θ-1/2)/T.ε)) := by
  rw [right_signed_seam E K hθ]
  have ht : (θ-1/2)/T.ε ∈ Ioo (-2) 2 :=
    ⟨(lt_div_iff₀ T.ε_pos).mpr (by linarith [hθ.1,T.ε_pos]),
      (div_lt_iff₀ T.ε_pos).mpr (by linarith [hθ.2,T.ε_pos])⟩
  exact tipGerm_depth T.rightBox T.right_norm false (abs_lt.mpr ht)

theorem sideDepth_smooth (U : Opens P) (s : Side) :
    ContMDiff nativeModel 𝓘(ℝ) ∞ (sideDepth U s) := by
  cases s
  · exact haHeight_smooth
  · exact contMDiff_const.sub haHeight_smooth

/-- The cap depth has zero velocity at either mark. The full derivative
is nonzero by the shared base-axis germ. -/
theorem seam_depth_hasDerivAt_zero {θ : ℝ} (hθ : θ = 0 ∨ θ = 1/2) :
    HasDerivAt (fun v => sideDepth U s (actualAngular E K v)) 0 θ := by
  let f : ℝ → ℝ := fun v => sideDepth U s (actualAngular E K v)
  have hf : ContDiff ℝ ∞ f :=
    contMDiff_iff_contDiff.mp ((sideDepth_smooth U s).comp (angular_smooth E K))
  have hzero : f θ = 0 := by
    rcases hθ with rfl | rfl
    · change sideDepth U s (actualCircle E K (circleParam 0)) = 0
      rw [actualCircle_start E K]
      exact (sideDepth_zero_iff s _).mpr (K.upper.source ▸ (K.upper_side_band 0).1)
    · change sideDepth U s (actualCircle E K (circleParam (1/2))) = 0
      rw [actualCircle_half E K]
      exact (sideDepth_zero_iff s _).mpr (K.upper.target ▸ (K.upper_side_band 1).1)
  have hmin : IsLocalMin f θ :=
    Filter.Eventually.of_forall (fun v => hzero.symm ▸ sideDepth_nonneg s (actualAngular E K v))
  have hd := (hf.differentiable (by simp) θ).hasDerivAt
  rwa [hmin.deriv_eq_zero] at hd

end Poincare4D.H1.Handle.I3AttachingCircle
