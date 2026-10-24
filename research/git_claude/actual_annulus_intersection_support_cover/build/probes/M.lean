import AnnulusOneChartLocalization

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAnnulusIntersectionSupportCoverNext
open Set Metric Topology unitInterval GlobalSelfPlumbing
open scoped ContDiff
open DifferentialGeometry.Topology
open ActualTerminalCompactChartCover (nativeBand)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)

/-- **UNPROVED specification (CL-ACTUAL-ANNULUS-INTERSECTION-SUPPORT-COVER).** For an arbitrary compact `A` and an
arbitrary OPEN permitted `U` containing `A ∩ range nativeBand`, there are finitely many three-layer nested ORIGINAL
chart balls such that:
- the outer chart images lie in `U` and avoid the whole physical boundary;
- the inner chart images cover the whole intersection;
- at each outer ball, the one-chart band localization holds exactly.

NOT claimed: multi-chart iteration, changed `C_j` arcs, framing, 4.2/4.3, infinite Casson, DET. -/
def annulusIntersectionSupportCoverTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∀ (A U : Set (FiniteKinkPlumbing.Space sign)), IsCompact A → IsOpen U →
      A ∩ range (nativeBand sign k r s) ⊆ U →
    ∃ (m : ℕ) (i : Fin m → ChartIndex n) (c : Fin m → Ambient) (ρ₁ ρ₂ ρ₃ : Fin m → ℝ),
      -- three nested positive radii
      (∀ j, 0 < ρ₁ j ∧ ρ₁ j < ρ₂ j ∧ ρ₂ j < ρ₃ j) ∧
      -- (1) the outer closed ball lies in the original chart source
      (∀ j, closedBall (c j) (ρ₃ j) ⊆ sourceSet (i j)) ∧
      -- (2) the outer chart image lies in the permitted open set
      (∀ j, chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (c j) (ρ₃ j)) ⊆ U) ∧
      -- (3) the inner chart images cover the WHOLE actual intersection
      (A ∩ range (nativeBand sign k r s) ⊆ ⋃ j, chartMap sign (i j) '' (Subtype.val ⁻¹' ball (c j) (ρ₁ j))) ∧
      -- (4) every outer support image is compact and disjoint from the ENTIRE physical boundary
      (∀ j, IsCompact (chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (c j) (ρ₃ j))) ∧
        Disjoint (chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (c j) (ρ₃ j)))
          (FiniteKinkBoundary.boundarySet sign)) ∧
      -- (5) the one-chart band localization (cf1c23d39) at EVERY outer closed ball
      (∀ j, ∃ (m' : ℕ) (D : Fin m' → Set (ℝ × ℝ)) (b : Fin m' → ℝ × ℝ → Ambient)
          (θ : Fin m' → ℝ × ℝ → loopCircle × I) (hb : ∀ l p, p ∈ D l → b l p ∈ sourceSet (i j)),
        (∀ l, IsCompact (D l)) ∧ (∀ l, ContDiff ℝ ∞ (b l)) ∧ (∀ l, ContinuousOn (θ l) (D l)) ∧
        (∀ l, D l ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
          ((∀ p : ℝ × ℝ, θ l p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
           (∀ p : ℝ × ℝ, θ l p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
        (∀ l, b l '' D l ⊆ closedBall (c j) (ρ₃ j)) ∧
        (⋃ l, θ l '' D l) =
          nativeBand sign k r s ⁻¹' (chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (c j) (ρ₃ j))) ∧
        (∀ l p (hp : p ∈ D l), chartMap sign (i j) ⟨b l p, hb l p hp⟩ = nativeBand sign k r s (θ l p)) ∧
        (⋃ l, chartMap sign (i j) '' (Subtype.val ⁻¹' (b l '' D l))) =
          range (nativeBand sign k r s) ∩ chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (c j) (ρ₃ j)))

end Poincare4D.ActualAnnulusIntersectionSupportCoverNext


noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAnnulusIntersectionSupportCoverProof
open Set Metric Topology unitInterval GlobalSelfPlumbing
open scoped ContDiff
open DifferentialGeometry.Topology
open ActualTerminalCompactChartCover (nativeBand)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualAnnulusIntersectionSupportCoverNext

/-- Every ORIGINAL native band point is physical interior (my af868319e block law). -/
theorem band_interior {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I) (hrs : r < s) (hs : (s:ℝ) < 1)
    (p : loopCircle × I) : nativeBand sign k r s p ∉ FiniteKinkBoundary.boundarySet sign :=
  ActualTerminalRayBlockInteriorProof.ray_not_mem sign k p.1 _
    (ActualTerminalRayBlockInteriorProof.convexComb_lt_one r s p.2
      (lt_trans (Subtype.coe_lt_coe.mpr hrs) hs) hs)

/-- An interior point of the permitted open `U` has an original chart closed ball with margin whose image is in `U`. -/
theorem local_ball {n : ℕ} (sign : Fin n → Bool) {U : Set (FiniteKinkPlumbing.Space sign)} (hU : IsOpen U)
    (x : FiniteKinkPlumbing.Space sign) (hx : x ∉ FiniteKinkBoundary.boundarySet sign) (hxU : x ∈ U) :
    ∃ w : (Σ i : ChartIndex n, sourceSet i × ℝ), 0 < w.2.2 ∧ chartMap sign w.1 w.2.1 = x ∧
      closedBall (w.2.1 : Ambient) w.2.2 ⊆ sourceSet w.1 ∧
      chartMap sign w.1 '' (Subtype.val ⁻¹' closedBall (w.2.1 : Ambient) w.2.2) ⊆ U := by
  obtain ⟨i, q, hq⟩ := FiniteOrientationTransitions.exists_chartMap sign x hx
  let O : Set Ambient := Subtype.val '' (chartMap sign i ⁻¹' U)
  have hO : IsOpen O := (FiniteOrientationTransitions.isOpen_sourceSet i).isOpenEmbedding_subtypeVal.isOpenMap _
    (hU.preimage (FiniteOrientationTransitions.isOpenEmbedding_chartMap sign i).continuous)
  have hqO : (q : Ambient) ∈ O := ⟨q, by rw [mem_preimage, hq]; exact hxU, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO _ hqO
  have hcb : closedBall (q : Ambient) (ε/2) ⊆ O := (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hOs : O ⊆ sourceSet i := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  refine ⟨⟨i, q, ε/2⟩, half_pos hε, hq, hcb.trans hOs, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨y', hy'U, hy'e⟩ := hcb hy
  have hyy : y' = y := Subtype.ext hy'e
  subst hyy
  exact hy'U

theorem annulusIntersectionSupportCoverTarget_holds : annulusIntersectionSupportCoverTarget := by
  intro n sign k r s hr hrs hs A U hA hU hAU
  classical
  let Z : Set (FiniteKinkPlumbing.Space sign) := A ∩ range (nativeBand sign k r s)
  have hZ : IsCompact Z := hA.inter_right
    (isCompact_range (ActualTerminalCompactChartCover.nativeBand_continuous sign k r s)).isClosed
  have hloc : ∀ x : Z, ∃ w : (Σ i : ChartIndex n, sourceSet i × ℝ), 0 < w.2.2 ∧
      chartMap sign w.1 w.2.1 = x ∧ closedBall (w.2.1 : Ambient) w.2.2 ⊆ sourceSet w.1 ∧
      chartMap sign w.1 '' (Subtype.val ⁻¹' closedBall (w.2.1 : Ambient) w.2.2) ⊆ U := by
    rintro ⟨x, hxA, p, rfl⟩
    exact local_ball sign hU _ (band_interior sign k r s hrs hs p) (hAU ⟨hxA, p, rfl⟩)
  let w : Z → (Σ i : ChartIndex n, sourceSet i × ℝ) := fun x => Classical.choose (hloc x)
  have hw : ∀ x : Z, 0 < (w x).2.2 ∧ chartMap sign (w x).1 (w x).2.1 = x ∧
      closedBall ((w x).2.1 : Ambient) (w x).2.2 ⊆ sourceSet (w x).1 ∧
      chartMap sign (w x).1 '' (Subtype.val ⁻¹' closedBall ((w x).2.1 : Ambient) (w x).2.2) ⊆ U :=
    fun x => Classical.choose_spec (hloc x)
  let V : Z → Set (FiniteKinkPlumbing.Space sign) := fun x =>
    chartMap sign (w x).1 '' (Subtype.val ⁻¹' ball ((w x).2.1 : Ambient) ((w x).2.2 / 4))
  have hVo : ∀ x, IsOpen (V x) := fun x =>
    (FiniteOrientationTransitions.isOpenEmbedding_chartMap sign _).isOpenMap _
      (isOpen_ball.preimage continuous_subtype_val)
  have hZV : Z ⊆ ⋃ x, V x := by
    intro y hy
    have h0 := (hw ⟨y, hy⟩).1
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, (w ⟨y, hy⟩).2.1, mem_ball_self (by linarith), (hw ⟨y, hy⟩).2.1⟩
  obtain ⟨t, ht⟩ := hZ.elim_finite_subcover V hVo hZV
  let e : Fin t.card ≃ t := t.equivFin.symm
  let x : Fin t.card → Z := fun j => (e j : Z)
  refine ⟨t.card, fun j => (w (x j)).1, fun j => ((w (x j)).2.1 : Ambient), fun j => (w (x j)).2.2 / 4,
    fun j => (w (x j)).2.2 / 2, fun j => (w (x j)).2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h0 := (hw (x j)).1
    exact ⟨by positivity, by linarith, by linarith⟩
  · exact fun j => (hw (x j)).2.2.1
  · exact fun j => (hw (x j)).2.2.2
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (ht hy)
    refine mem_iUnion.mpr ⟨e.symm ⟨z, hz⟩, ?_⟩
    have hxj : x (e.symm ⟨z, hz⟩) = z := by
      simp only [x, Equiv.apply_symm_apply]
    show y ∈ V (x (e.symm ⟨z, hz⟩))
    rw [hxj]
    exact hyz
  · intro j
    refine ⟨ActualAnnulusOneChartLocalizationProof.isCompact_chartImage sign _ (isCompact_closedBall _ _)
      (hw (x j)).2.2.1, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨y, -, rfl⟩
    exact FiniteOrientationTransitions.chartMap_not_mem_boundary sign _ y
  · intro j
    exact ActualAnnulusOneChartLocalizationProof.block_local sign k r s hr hrs hs _ _
      (isCompact_closedBall _ _) (hw (x j)).2.2.1

end Poincare4D.ActualAnnulusIntersectionSupportCoverProof

#print axioms Poincare4D.ActualAnnulusIntersectionSupportCoverProof.annulusIntersectionSupportCoverTarget_holds
