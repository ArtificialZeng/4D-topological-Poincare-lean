import MultibandCoreStep

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeMultibandAvoidance
open ActualNativeFiniteAvoidance
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalCompactChartCover (nativeBand)

/-- Genuine finite iteration in the ORIGINAL quotient. All local operations,
support neighborhoods, residual compactness and smooth-image updates are supplied. -/
theorem nativeMultibandAvoidanceTarget_holds : nativeMultibandAvoidanceTarget := by
  intro n sign κ _ k r s hrs ι _ c D f U hD hf hfs hU hAU
  classical
  let A : Set (FiniteKinkPlumbing.Space sign) :=
    ⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))
  let B : Set (FiniteKinkPlumbing.Space sign) := ⋃ l, range (nativeBand sign (k l) (r l) (s l))
  have hA : CurveImage sign A := ⟨ι,inferInstance,c,D,f,hD,hf,hfs,rfl⟩
  have hB : IsCompact B := isCompact_iUnion fun l => isCompact_range
    (ActualTerminalCompactChartCover.nativeBand_continuous sign (k l) (r l) (s l))
  obtain ⟨m,i,z,ρ₁,ρ₂,ρ₃,hpos,hsource,hKU,hcover,houter,hlocal⟩ :=
    ActualFiniteNativeBandCoreProof.finiteNativeBandCoreTarget_holds.2
      n sign κ k r s hrs A U (curveImage_compact hA) hU hAU
  let O : Set (FiniteKinkPlumbing.Space sign) :=
    ⋃ j, chartMap sign (i j) '' (Subtype.val ⁻¹' ball (z j) (ρ₁ j))
  have hO : IsOpen O := isOpen_iUnion fun j =>
    (FiniteOrientationTransitions.isOpenEmbedding_chartMap sign (i j)).isOpenMap _
      (isOpen_ball.preimage continuous_subtype_val)
  let C : Fin m → Set (FiniteKinkPlumbing.Space sign) := fun j =>
    B ∩ chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (z j) (ρ₁ j))
  have hC : ∀ j, IsCompact (C j) := by
    intro j
    have hsrc : closedBall (z j) (ρ₁ j) ⊆ sourceSet (i j) :=
      (closedBall_subset_closedBall ((hpos j).2.1.le.trans (hpos j).2.2.le)).trans (hsource j)
    exact hB.inter_right (ActualAnnulusOneChartLocalizationProof.isCompact_chartImage sign (i j)
      (isCompact_closedBall _ _) hsrc).isClosed
  let T : Set (FiniteKinkPlumbing.Space sign) := B \ O
  have hT : IsCompact T := hB.diff hO
  have hAT : Disjoint A T := by
    apply Set.disjoint_left.mpr
    intro x hxA hxT
    exact hxT.2 (hcover ⟨hxA,hxT.1⟩)
  have step : ∀ j A' T', CurveImage sign A' → IsCompact T' → Disjoint A' T' →
      ∃ H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign,
        Controlled U (FiniteKinkBoundary.boundarySet sign) H ∧ CurveImage sign (H 1 '' A') ∧
          Disjoint (H 1 '' A') T' ∧ Disjoint (H 1 '' A') (C j) := by
    intro j A' T' hA' hT' hsep
    exact multiband_core_step sign κ k r s hrs U (i j) (z j) (ρ₁ j) (ρ₂ j) (ρ₃ j)
      (hpos j).1 (hpos j).2.1 (hpos j).2.2 (hsource j) (hKU j) A' T' hA' hT' hsep
  obtain ⟨H,hH,hQnew,hsepT,hsepC⟩ :=
    finite_clearing U (FiniteKinkBoundary.boundarySet sign) (CurveImage sign) C hC step
      Finset.univ A T hA hT hAT
  have hclear : Disjoint (H 1 '' A) B := by
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    by_cases hxO : x ∈ O
    · obtain ⟨j,q,hq,hqx⟩ := mem_iUnion.mp hxO
      have hxC : x ∈ C j := ⟨hxB,q,ball_subset_closedBall hq,hqx⟩
      exact Set.disjoint_left.mp (hsepC j (Finset.mem_univ j)) hxA hxC
    · exact Set.disjoint_left.mp hsepT hxA ⟨hxB,hxO⟩
  obtain ⟨hc,hi,hzero,htail,K,hK,hKU',hfix,hbd⟩ := hH
  refine ⟨H,K,hc,hi,hzero,htail,hK,hKU',hfix,?_,hbd,hclear,hQnew⟩
  intro t
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hnot
  exact hx (hfix t x hnot).1

theorem exact_consumer : nativeMultibandAvoidanceTarget := exactRaw nativeMultibandAvoidanceTarget_holds

end Poincare4D.ActualNativeMultibandAvoidance
