import Submission.P4D.Port436
import Submission.P4D.DerivedHandlePair
import Submission.P4D.Poincare4D.BasicTopology

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace DS056OriginalTopcellHoleFamily

/-- The normalized hole chart: scalar expansion by `ρ`, then the actual cell chart,
then the original outer chart. -/
def holeChart {M : Type*} [TopologicalSpace M] (ρ : ℝ) (hρ : 0 < ρ) (c : OpenPartialHomeomorph Euclidean4 Euclidean4)
    (χ : OpenPartialHomeomorph Euclidean4 M) : OpenPartialHomeomorph Euclidean4 M :=
  (Homeomorph.smulOfNeZero ρ hρ.ne').toOpenPartialHomeomorph.trans (c.trans χ)

theorem holeChart_apply {M : Type*} [TopologicalSpace M] (ρ : ℝ) (hρ : 0 < ρ) (c : OpenPartialHomeomorph Euclidean4 Euclidean4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (x : Euclidean4) :
    holeChart ρ hρ c χ x = χ (c (ρ • x)) := by
  rw [holeChart, OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply,
    Homeomorph.toOpenPartialHomeomorph_apply]
  rfl

theorem holeChart_source {M : Type*} [TopologicalSpace M] (ρ : ℝ) (hρ : 0 < ρ) (c : OpenPartialHomeomorph Euclidean4 Euclidean4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (hsrc : c.source = univ) :
    (holeChart ρ hρ c χ).source = {x : Euclidean4 | c (ρ • x) ∈ χ.source} := by
  rw [holeChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, hsrc]
  ext x
  simp [Homeomorph.toOpenPartialHomeomorph_apply]

/-- The scalar map sends a closed ball of radius `r` to the closed ball of radius
`ρ * r`. -/
theorem smul_image_closedBall (ρ : ℝ) (hρ : 0 < ρ) (r : ℝ) :
    (fun x : Euclidean4 => ρ • x) '' closedBall (0 : Euclidean4) r =
      closedBall (0 : Euclidean4) (ρ * r) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    rw [mem_closedBall, dist_zero_right] at hx
    nlinarith
  · intro hy
    rw [mem_closedBall, dist_zero_right] at hy
    refine ⟨ρ⁻¹ • y, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hρ)]
      have hmul : ρ⁻¹ * ‖y‖ ≤ r := by
        rw [inv_mul_le_iff₀ hρ]
        exact hy
      exact hmul
    · change ρ • (ρ⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hρ), one_smul]

theorem holeChart_image {M : Type*} [TopologicalSpace M] (ρ : ℝ) (hρ : 0 < ρ) (c : OpenPartialHomeomorph Euclidean4 Euclidean4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (r : ℝ) :
    holeChart ρ hρ c χ '' closedBall (0 : Euclidean4) r =
      χ '' (c '' closedBall (0 : Euclidean4) (ρ * r)) := by
  have hcoe : ⇑(holeChart ρ hρ c χ) = ⇑χ ∘ ⇑c ∘ fun x : Euclidean4 => ρ • x := by
    funext x
    rw [holeChart_apply]
    rfl
  rw [hcoe, Set.image_comp, Set.image_comp, smul_image_closedBall ρ hρ r]

/-- The same original top-cell holes as a genuine chart family.  The selected finite
top faces, the original cell charts, every prescribed radius and the original outer
chart are preserved. -/
theorem exists_original_topcell_hole_family
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (R : Geometry.SimplicialComplex ℝ Euclidean4) [Finite R.faces]
    (T : Set (Finset Euclidean4)) (hTR : T ⊆ R.faces)
    (hcard : ∀ s ∈ T, s.card = 5)
    (χ : OpenPartialHomeomorph Euclidean4 M)
    (hχ : ∀ s : T, (derivedNeighborhoodCell R s.val).space ⊆ χ.source)
    (c : T → OpenPartialHomeomorph Euclidean4 Euclidean4)
    (hsrc : ∀ s, (c s).source = univ)
    (hcell : ∀ s, c s '' closedBall (0 : Euclidean4) 1 =
      (derivedNeighborhoodCell R s.val).space)
    (ρ : T → ℝ) (hρ : ∀ s, 0 < ρ s) (hρhalf : ∀ s, ρ s < 1/2) :
    ∃ d : T → OpenPartialHomeomorph Euclidean4 M,
      (∀ s x, d s x = χ (c s ((ρ s) • x))) ∧
      (∀ s, closedBall (0 : Euclidean4) 2 ⊆ (d s).source) ∧
      (∀ s, d s '' closedBall (0 : Euclidean4) 1 =
        χ '' (c s '' closedBall (0 : Euclidean4) (ρ s))) ∧
      (∀ s, d s '' closedBall (0 : Euclidean4) 2 =
        χ '' (c s '' closedBall (0 : Euclidean4) (2*ρ s))) ∧
      (∀ s, d s '' closedBall (0 : Euclidean4) 2 ⊆
        χ '' (derivedNeighborhoodCell R s.val).space) ∧
      (∀ s, IsCompact (d s '' closedBall (0 : Euclidean4) 2)) ∧
      Pairwise (fun s t => Disjoint
        (d s '' closedBall (0 : Euclidean4) 2)
        (d t '' closedBall (0 : Euclidean4) 2)) ∧
      LocallyFinite (fun s => d s '' closedBall (0 : Euclidean4) 2) ∧
      (⋃ s, d s '' closedBall (0 : Euclidean4) 1) =
        χ '' (⋃ s : T, c s '' closedBall (0 : Euclidean4) (ρ s)) := by
  classical
  have hRfin : R.faces.Finite := Set.finite_coe_iff.mp inferInstance
  have hTfin : T.Finite := hRfin.subset hTR
  let d : T → OpenPartialHomeomorph Euclidean4 M :=
    fun s => holeChart (ρ s) (hρ s) (c s) χ
  -- the radius-two coordinate ball lands inside the prescribed cell chart source
  have hsource : ∀ s, closedBall (0 : Euclidean4) 2 ⊆ (d s).source := by
    intro s x hx
    rw [holeChart_source (ρ s) (hρ s) (c s) χ (hsrc s)]
    apply hχ s
    rw [← hcell s]
    refine ⟨ρ s • x, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ s)]
    have h1 : ρ s * ‖x‖ ≤ ρ s * 2 :=
      mul_le_mul_of_nonneg_left hx (le_of_lt (hρ s))
    have h2 : ρ s * 2 < 1 := by nlinarith [hρhalf s]
    linarith
  have himg1 : ∀ s, d s '' closedBall (0 : Euclidean4) 1 =
      χ '' (c s '' closedBall (0 : Euclidean4) (ρ s)) := by
    intro s
    have h := holeChart_image (ρ s) (hρ s) (c s) χ 1
    simpa [d, mul_one] using h
  have himg2 : ∀ s, d s '' closedBall (0 : Euclidean4) 2 =
      χ '' (c s '' closedBall (0 : Euclidean4) (2 * ρ s)) := by
    intro s
    have h := holeChart_image (ρ s) (hρ s) (c s) χ 2
    rw [h, mul_comm]
  have hsub : ∀ s, d s '' closedBall (0 : Euclidean4) 2 ⊆
      χ '' (derivedNeighborhoodCell R s.val).space := by
    intro s y hy
    rw [himg2 s] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨z, ?_, rfl⟩
    rw [← hcell s]
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, Metric.closedBall_subset_closedBall (by nlinarith [hρhalf s]) hw, rfl⟩
  refine ⟨d, fun s x => holeChart_apply (ρ s) (hρ s) (c s) χ x, hsource, himg1, himg2,
    hsub, ?_, ?_, ?_, ?_⟩
  · intro s
    exact (isCompact_closedBall (0 : Euclidean4) 2).image_of_continuousOn
      ((d s).continuousOn.mono (hsource s))
  · intro s t hst
    rw [Set.disjoint_left]
    intro y hy hyt
    obtain ⟨a, ha, hay⟩ := hsub s hy
    obtain ⟨b, hb, hby⟩ := hsub t hyt
    have hasrc : a ∈ χ.source := hχ s ha
    have hbsrc : b ∈ χ.source := hχ t hb
    have hab : a = b := χ.injOn hasrc hbsrc (hay.trans hby.symm)
    have hdisj : Disjoint (derivedNeighborhoodCell R s.val).space
        (derivedNeighborhoodCell R t.val).space := by
      apply disjoint_derivedNeighborhoodCell_space R (hTR s.property) (hTR t.property)
      · intro hsub'
        exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le hsub' (by
          rw [hcard t t.property, hcard s s.property])))
      · intro hsub'
        exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le hsub' (by
          rw [hcard s s.property, hcard t t.property])).symm)
    exact (Set.disjoint_left.mp hdisj) ha (hab ▸ hb)
  · exact @locallyFinite_of_finite T M _ hTfin.to_subtype
      (fun s => d s '' closedBall (0 : Euclidean4) 2)
  · rw [Set.image_iUnion]
    exact Set.iUnion_congr fun s => himg1 s

end DS056OriginalTopcellHoleFamily
#print axioms DS056OriginalTopcellHoleFamily.exists_original_topcell_hole_family
#print axioms DS056OriginalTopcellHoleFamily.holeChart_apply
#print axioms DS056OriginalTopcellHoleFamily.holeChart_source
#print axioms DS056OriginalTopcellHoleFamily.smul_image_closedBall
#print axioms DS056OriginalTopcellHoleFamily.holeChart_image
