import GPLCompressionNormalTube

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.Thm51Rows34
open R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {X : Type*} [TopologicalSpace X] {τ : C(S1 × S1, X)}
  {K : TorusCompression τ} {δ : ℝ} (A : CompressionNormalTube K δ)

/-- Endpoint offsets are smooth in the actual transverse meridian
parameter. -/
theorem roundedCompression_normal_smooth (δ : ℝ) (b : Bool) :
    ContDiff ℝ ∞ (fun s : ℝ => (roundedPositive δ s, roundingAngle b s (roundedPositive δ s))) :=
  (roundedPositive_smooth δ).prodMk
    (contDiff_const.mul ((contDiff_id.sub (roundedPositive_smooth δ)).div_const 2))

/-- The rounded radial and phase offsets recover the meridian parameter
by a linear read, so its transverse derivative does not vanish. -/
theorem roundedCompression_normal_rank (δ : ℝ) (b : Bool) (s : ℝ) :
    Function.Injective (fderiv ℝ
      (fun z : ℝ => (roundedPositive δ z, roundingAngle b z (roundedPositive δ z))) s) := by
  let G : ℝ → ℝ × ℝ := fun z => (roundedPositive δ z, roundingAngle b z (roundedPositive δ z))
  let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ +
    (if b then (2 : ℝ) else -2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have he : L ∘ G = id := by
    funext z
    cases b <;> simp [L, G, roundingAngle, smul_eq_mul] <;> ring
  have hG : DifferentiableAt ℝ G s :=
    (roundedCompression_normal_smooth δ b).differentiable (by simp) s
  have hd : fderiv ℝ (L ∘ G) s = L.comp (fderiv ℝ G s) :=
    (L.hasFDerivAt.comp s hG.hasFDerivAt).fderiv
  rw [he, fderiv_id] at hd
  intro x y hxy
  have h := congrArg L hxy
  change (L.comp (fderiv ℝ G s)) x = (L.comp (fderiv ℝ G s)) y at h
  rw [← hd] at h
  exact h

private def roundingPatch (δ : ℝ) : Option Bool → Set (unitInterval × CylinderSphere)
  | none => Prod.snd ⁻¹' compressionExterior δ
  | some b => Prod.snd ⁻¹' compressionBand δ b

private theorem roundingPatch_closed (i : Option Bool) : IsClosed (roundingPatch δ i) := by
  cases i
  · exact (compressionExterior_closed δ).preimage continuous_snd
  · exact (compressionBand_closed δ _).preimage continuous_snd

private theorem roundingPatch_cover (δ : ℝ) : ⋃ i, roundingPatch δ i = univ := by
  classical
  apply eq_univ_of_forall
  intro q
  by_cases h : ∃ b : Bool, q.2 ∈ compressionBand δ b
  · obtain ⟨b, hb⟩ := h
    exact mem_iUnion.mpr ⟨some b, hb⟩
  · exact mem_iUnion.mpr ⟨none, fun b => le_of_lt (lt_of_not_ge
      (fun hb : |compressionDepth b q.2| ≤ δ => h ⟨b, hb⟩))⟩

private def roundingPatchMap (A : CompressionNormalTube K δ) : ∀ i : Option Bool, C(roundingPatch δ i, X)
  | none => ⟨fun q => K.sphere q.val.2, K.sphere.continuous.comp
      (continuous_snd.comp continuous_subtype_val)⟩
  | some b =>
    let f : roundingPatch δ (some b) → unitInterval × compressionBand δ b :=
      fun q => (q.val.1, ⟨q.val.2, q.property⟩)
    let hf : Continuous f :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun q => q.property))
    ⟨A.chart ∘ roundingCoordinates A b ∘ f, A.chart.continuousOn.comp_continuous
      ((roundingCoordinates_continuous A b).comp hf) (fun _ => roundingCoordinates_in_source A b _)⟩

private theorem roundingPatch_compatible (i j : Option Bool) (q : unitInterval × CylinderSphere)
    (hi : q ∈ roundingPatch δ i) (hj : q ∈ roundingPatch δ j) :
    roundingPatchMap A i ⟨q, hi⟩ = roundingPatchMap A j ⟨q, hj⟩ := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b =>
      exact (roundingCoordinates_boundary A b q.1 ⟨q.2, hj⟩ (hi b)).symm
  | some b =>
    cases j with
    | none => exact roundingCoordinates_boundary A b q.1 ⟨q.2, hi⟩ (hj b)
    | some c =>
      cases b <;> cases c
      · rfl
      · exact ((Set.disjoint_left.mp (compressionBands_disjoint A.small)) hi hj).elim
      · exact ((Set.disjoint_left.mp (compressionBands_disjoint A.small)) hj hi).elim
      · rfl

/-- The explicit jointly continuous rounding track on the original
cylinder sphere, with values in its original ambient carrier. -/
def compressionRoundingTrack : C(unitInterval × CylinderSphere, X) :=
  ContinuousMap.liftClosedCover (roundingPatch δ) (roundingPatchMap A)
    (roundingPatch_compatible A) (roundingPatch_cover δ) roundingPatch_closed
    (locallyFinite_of_finite _)

theorem compressionRoundingTrack_onBand (b : Bool) (t : unitInterval) (p : compressionBand δ b) :
    compressionRoundingTrack A (t, p) = A.chart (roundingCoordinates A b (t, p)) :=
  ContinuousMap.liftClosedCover_coe (S := roundingPatch δ) (φ := roundingPatchMap A)
    (i := some b) ⟨(t, p), p.property⟩

theorem compressionRoundingTrack_fixed_exterior (t : unitInterval) {p : CylinderSphere}
    (hp : p ∈ compressionExterior δ) : compressionRoundingTrack A (t, p) = K.sphere p :=
  ContinuousMap.liftClosedCover_coe (S := roundingPatch δ) (φ := roundingPatchMap A)
    (i := none) ⟨(t, p), hp⟩

theorem compressionRoundingTrack_initial (p : CylinderSphere) :
    compressionRoundingTrack A (0, p) = K.sphere p := by
  classical
  by_cases h : ∃ b : Bool, p ∈ compressionBand δ b
  · obtain ⟨b, hb⟩ := h
    exact (compressionRoundingTrack_onBand A b 0 ⟨p, hb⟩).trans
      (roundingCoordinates_initial A b ⟨p, hb⟩)
  · exact compressionRoundingTrack_fixed_exterior A 0
      (fun b => le_of_lt (lt_of_not_ge (fun hb : |compressionDepth b p| ≤ δ => h ⟨b, hb⟩)))

def compressionRims : Set CylinderSphere :=
  TorusCompression.piece true ∩ TorusCompression.piece false

theorem compressionRoundingTrack_fixed_rims (t : unitInterval) {p : CylinderSphere}
    (hp : p ∈ compressionRims) : compressionRoundingTrack A (t, p) = K.sphere p := by
  have hcap : p.val.2 = 0 ∨ p.val.2 = 1 := hp.2
  obtain ⟨b, hb⟩ : ∃ b : Bool, compressionHeight b p = 0 := by
    rcases hcap with h | h
    · exact ⟨false, by simp [compressionHeight, h]⟩
    · exact ⟨true, by simp [compressionHeight, h]⟩
  have hdepth : compressionDepth b p = 0 := by
    rw [compressionDepth_side b p hp.1, hb, mul_zero]
  have hband : p ∈ compressionBand δ b := by
    change |compressionDepth b p| ≤ δ
    rw [hdepth, abs_zero]
    exact A.positive.le
  exact (compressionRoundingTrack_onBand A b t ⟨p, hband⟩).trans
    (roundingCoordinates_rim A b t ⟨p, hband⟩ hdepth)

/-- The terminal sphere is the actual smooth-profile endpoint on the
same physical source. -/
def roundedCompression : C(CylinderSphere, X) :=
  (compressionRoundingTrack A).comp ⟨fun p => (1, p), continuous_const.prodMk continuous_id⟩

theorem roundedCompression_onBand (b : Bool) (p : compressionBand δ b) :
    roundedCompression A p =
      let s := compressionDepth b p
      let v := roundedPositive δ s
      A.chart ((1 + v)⁻¹ • (compressionBandDirection A.small b p : ℂ),
        (compressionPhase K.phase (roundingAngle b s v) : ℂ)) := by
  change compressionRoundingTrack A (1, p) = _
  rw [compressionRoundingTrack_onBand A b 1 p]
  simp only [roundingCoordinates, roundingProfile_terminal]

/-- Relative homotopy fixed on both original rims and the exterior of
the two rounding neighborhoods. -/
def compressionRoundedHomotopy :
    K.sphere.HomotopyRel (roundedCompression A) (compressionExterior δ ∪ compressionRims) where
  toHomotopy := {
    toContinuousMap := compressionRoundingTrack A
    map_zero_left := compressionRoundingTrack_initial A
    map_one_left := fun _ => rfl }
  prop' t p hp := hp.elim (compressionRoundingTrack_fixed_exterior A t)
    (compressionRoundingTrack_fixed_rims A t)

/-- The exact homotopy field required by Row3WhitneyDual, for the chosen
literal Row3 compression and the explicitly rounded endpoint. -/
theorem row3Rounded_from_compression {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (T : CompressionNormalTube (R.compression a.1 a.2) δ) :
    (R.compression a.1 a.2).sphere.Homotopic
      (roundedCompression T : C(CylinderSphere, Complement Q)) :=
  ⟨(compressionRoundedHomotopy T).toHomotopy⟩

end Poincare4D.Thm51Rows34
