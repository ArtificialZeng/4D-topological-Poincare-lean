import TerminalShadowChartPieces

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAnnulusOneChartLocalizationNext
open Set Topology unitInterval GlobalSelfPlumbing
open scoped ContDiff
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers
open ActualTerminalCompactChartCover (nativeBand)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)

/-- **UNPROVED specification (CL-ACTUAL-ANNULUS-ONE-CHART-LOCALIZATION).** The ORIGINAL native annular band
localized into ONE chosen canonical chart `i` and ONE chosen compact `K ⊆ sourceSet i`:
- finite compact pieces with globally smooth coordinates in `K`;
- the literal half-circle parameters;
- the EXACT parameter-set and image equalities;
- the full pointwise mark, and the SAME-Stage shadow marking.

NOT claimed: changed `C_j` arcs, multi-chart iteration, old-pair protection (root), framing, Whitney, DET. -/
def annulusOneChartLocalizationTarget : Prop :=
  -- the ORIGINAL finite block, ONE chosen chart i, ONE chosen compact K ⊆ sourceSet i
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∀ (i : ChartIndex n) (K : Set Ambient), IsCompact K → K ⊆ sourceSet i →
    ∃ (m : ℕ) (D : Fin m → Set (ℝ × ℝ)) (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet i),
      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (∀ j, D j ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
        ((∀ p : ℝ × ℝ, θ j p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
         (∀ p : ℝ × ℝ, θ j p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
      -- (1) every coordinate lands in the chosen compact K
      (∀ j, b j '' D j ⊆ K) ∧
      -- (2) EXACT original parameter set
      (⋃ j, θ j '' D j) = nativeBand sign k r s ⁻¹' (chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
      -- (3) full pointwise original mark in the ONE chart i
      (∀ j p (hp : p ∈ D j), chartMap sign i ⟨b j p, hb j p hp⟩ = nativeBand sign k r s (θ j p)) ∧
      -- (4) exact image equality
      (⋃ j, chartMap sign i '' (Subtype.val ⁻¹' (b j '' D j))) =
        range (nativeBand sign k r s) ∩ chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
  -- (5) the SAME original Stage through the original terminal block
  (∀ (T : LevelTree) (N : ℕ) (q : TerminalPort T N) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∀ (i : ChartIndex (T.kinkCount N q.1)) (K : Set Ambient), IsCompact K → K ⊆ sourceSet i →
    ∃ (m : ℕ) (D : Fin m → Set (ℝ × ℝ)) (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet i),
      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (∀ j, D j ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
        ((∀ p : ℝ × ℝ, θ j p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
         (∀ p : ℝ × ℝ, θ j p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
      -- (1) every coordinate lands in the chosen compact K
      (∀ j, b j '' D j ⊆ K) ∧
      (⋃ j, θ j '' D j) =
        nativeBand (T.sign N q.1) q.2 r s ⁻¹' (chartMap (T.sign N q.1) i '' (Subtype.val ⁻¹' K)) ∧
      ∀ j p (hp : p ∈ D j), stageBlock T N N le_rfl q.1 (chartMap (T.sign N q.1) i ⟨b j p, hb j p hp⟩) =
        shadow T N (originalCircle T N q) r s (θ j p))

end Poincare4D.ActualAnnulusOneChartLocalizationNext


noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAnnulusOneChartLocalizationProof
open Set Topology unitInterval GlobalSelfPlumbing
open scoped ContDiff
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers
open ActualTerminalCompactChartCover (nativeBand)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualAnnulusOneChartLocalizationNext

/-- The canonical chart transition is affine with continuous-linear part, hence globally smooth. -/
theorem transition_contDiff {n : ℕ} (sign : Fin n → Bool) (i j : ChartIndex n) :
    ContDiff ℝ ∞ (FiniteOrientationTransitions.transition sign i j) := by
  unfold FiniteOrientationTransitions.transition
  exact (FiniteOrientationTransitions.transitionLinear sign i j).contDiff.add contDiff_const

/-- The chart image of a compact `K ⊆ sourceSet i` is compact (hence closed in the T2 original quotient). -/
theorem isCompact_chartImage {n : ℕ} (sign : Fin n → Bool) (i : ChartIndex n) {K : Set Ambient}
    (hK : IsCompact K) (hKs : K ⊆ sourceSet i) :
    IsCompact (chartMap sign i '' (Subtype.val ⁻¹' K)) := by
  have h : IsCompact (Subtype.val ⁻¹' K : Set (sourceSet i)) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hKs]
    exact hK
  exact h.image (FiniteOrientationTransitions.isOpenEmbedding_chartMap sign i).continuous

/-- Clause (1)–(4): localization of the native band into ONE chart `i` and ONE compact `K`. -/
theorem block_local {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (hr : 0 < (r : ℝ)) (hrs : r < s) (hs : (s : ℝ) < 1)
    (i : ChartIndex n) (K : Set Ambient) (hK : IsCompact K) (hKs : K ⊆ sourceSet i) :
    ∃ (m : ℕ) (D : Fin m → Set (ℝ × ℝ)) (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet i),
      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (∀ j, D j ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
        ((∀ p : ℝ × ℝ, θ j p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
         (∀ p : ℝ × ℝ, θ j p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
      (∀ j, b j '' D j ⊆ K) ∧
      (⋃ j, θ j '' D j) = nativeBand sign k r s ⁻¹' (chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
      (∀ j p (hp : p ∈ D j), chartMap sign i ⟨b j p, hb j p hp⟩ = nativeBand sign k r s (θ j p)) ∧
      (⋃ j, chartMap sign i '' (Subtype.val ⁻¹' (b j '' D j))) =
        range (nativeBand sign k r s) ∩ chartMap sign i '' (Subtype.val ⁻¹' K) := by
  obtain ⟨m, c, D, b, θ, hb, h1, h2, h3, h4, h5, h6⟩ :=
    ActualTerminalShadowChartPiecesProof.terminalShadowChartPiecesTarget_holds.1 n sign k r s hr hrs hs
  let C : Set (FiniteKinkPlumbing.Space sign) := chartMap sign i '' (Subtype.val ⁻¹' K)
  have hCc : IsClosed C := (isCompact_chartImage sign i hK hKs).isClosed
  let D' : Fin m → Set (ℝ × ℝ) := fun j => D j ∩ (fun p => nativeBand sign k r s (θ j p)) ⁻¹' C
  let b' : Fin m → ℝ × ℝ → Ambient := fun j => FiniteOrientationTransitions.transition sign (c j) i ∘ b j
  -- the canonical overlap law: the chart-i coordinate of every kept point is EXACTLY the transported one
  have key : ∀ j p, p ∈ D' j → ∃ q : sourceSet i, (q : Ambient) ∈ K ∧ (q : Ambient) = b' j p ∧
      chartMap sign i q = nativeBand sign k r s (θ j p) := by
    intro j p hp
    obtain ⟨q, hqK, hq⟩ := hp.2
    exact ⟨q, hqK, FiniteOrientationTransitions.chartMap_overlap_transition sign (c j) i
      ⟨b j p, hb j p hp.1⟩ q ((h6 j p hp.1).trans hq.symm), hq⟩
  have hbK : ∀ j p, p ∈ D' j → b' j p ∈ K := by
    intro j p hp
    obtain ⟨q, hqK, hqe, -⟩ := key j p hp
    rw [← hqe]
    exact hqK
  have hparam : (⋃ j, θ j '' D' j) = nativeBand sign k r s ⁻¹' C := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.mp hx
      exact hp.2
    · intro hx
      have hu : x ∈ ⋃ j, θ j '' D j := by rw [h4]; trivial
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨j, p, ⟨hp, hx⟩, rfl⟩
  have hmark : ∀ j p (hp : p ∈ D' j),
      chartMap sign i ⟨b' j p, hKs (hbK j p hp)⟩ = nativeBand sign k r s (θ j p) := by
    intro j p hp
    obtain ⟨q, -, hqe, hq⟩ := key j p hp
    rw [show (⟨b' j p, hKs (hbK j p hp)⟩ : sourceSet i) = q from Subtype.ext hqe.symm]
    exact hq
  refine ⟨m, D', b', θ, fun j p hp => hKs (hbK j p hp), ?_, ?_, ?_, ?_, ?_, hparam, hmark, ?_⟩
  · intro j
    have hcl : IsClosed (D' j) :=
      ((ActualTerminalCompactChartCover.nativeBand_continuous sign k r s).comp_continuousOn
        (h3 j)).preimage_isClosed_of_isClosed (h1 j).isClosed hCc
    exact (h1 j).of_isClosed_subset hcl inter_subset_left
  · exact fun j => (transition_contDiff sign (c j) i).comp (h2 j)
  · exact fun j => (h3 j).mono inter_subset_left
  · exact fun j => ⟨inter_subset_left.trans (h5 j).1, (h5 j).2⟩
  · rintro j _ ⟨p, hp, rfl⟩
    exact hbK j p hp
  · ext y
    constructor
    · intro hy
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.mp hy
      obtain ⟨p, hp, hpq⟩ := hq
      obtain ⟨q', hq'K, hq'e, hq'⟩ := key j p hp
      have hqq : q = q' := Subtype.ext (hpq.symm.trans hq'e.symm)
      subst hqq
      exact ⟨⟨θ j p, hq'.symm⟩, ⟨q, hq'K, rfl⟩⟩
    · rintro ⟨⟨x, rfl⟩, hy⟩
      have hx : x ∈ ⋃ j, θ j '' D' j := by rw [hparam]; exact hy
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.mp hx
      obtain ⟨q, -, hqe, hq⟩ := key j p hp
      exact mem_iUnion.mpr ⟨j, q, ⟨p, hp, hqe.symm⟩, hq⟩

theorem annulusOneChartLocalizationTarget_holds : annulusOneChartLocalizationTarget := by
  refine ⟨fun n sign k r s hr hrs hs i K hK hKs => block_local sign k r s hr hrs hs i K hK hKs, ?_⟩
  intro T N q r s hr hrs hs i K hK hKs
  obtain ⟨m, D, b, θ, hb, h1, h2, h3, h5, hK', hparam, hmark, -⟩ :=
    block_local (T.sign N q.1) q.2 r s hr hrs hs i K hK hKs
  refine ⟨m, D, b, θ, hb, h1, h2, h3, h5, hK', hparam, fun j p hp => ?_⟩
  rw [hmark j p hp]
  exact (ActualTerminalShadowSmoothPieces.original_stage_ray T N q (θ j p).1
    (Icc.convexComb r s (θ j p).2)).symm

end Poincare4D.ActualAnnulusOneChartLocalizationProof

#print axioms Poincare4D.ActualAnnulusOneChartLocalizationProof.annulusOneChartLocalizationTarget_holds
