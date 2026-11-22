import A9AUnfoldCap

/-!
# A9AUnfoldSphere: Unfolded rounded sphere on `CylinderSphere`, relative homotopy, and meridian read (T2, part 3b)

Pastes `row3UnfoldedCapHomotopy` onto both ends of `CylinderSphere`, then applies the exact
one-sided rounding band `row3InwardRoundingBand` to obtain `row3UnfoldedRounded R a hδ hw`.
Proves:
- `row3UnfoldedRoundedFromOriginal`: relative homotopy from `(R.compression a.1 a.2).sphere`,
- `row3UnfoldedRoundedFromInward`: relative homotopy composing with `row3InwardRoundedFromOriginal`,
- `row3UnfoldedRounded_from_compression`: literal `Row3WhitneyDual.from_compression` type,
- `row3UnfoldedRounded_meridian`: exact agreement with `unfoldedRoundingRead` on ALL `s ∈ [-δ, 1/3]`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.A9A
open Set Metric Topology
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {Q : LevelTree} (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)

private def capSpherePatch (b : Bool) : Set (unitInterval × CylinderSphere) :=
  Prod.snd ⁻¹' TorusCompression.piece b

private def capSpherePieceMap : ∀ b : Bool, C(capSpherePatch b, Complement Q)
  | false => (row3UnfoldedCapHomotopy R a).toContinuousMap.comp
      ⟨fun p => (p.val.1, p.val.2.val.1),
        (continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))⟩
  | true => (R.compression a.1 a.2).sphere.comp
      ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩

private theorem capSphere_agree (p : unitInterval × CylinderSphere)
    (hc : p ∈ capSpherePatch false) (hs : p ∈ capSpherePatch true) :
    capSpherePieceMap R a false ⟨p, hc⟩ = capSpherePieceMap R a true ⟨p, hs⟩ :=
  ((row3UnfoldedCapHomotopy R a).prop' p.1 p.2.val.1 hs).trans (compressionSphere_cap _ p.2 hc).symm

private def capSphereTrack : C(unitInterval × CylinderSphere, Complement Q) :=
  ContinuousMap.liftClosedCover capSpherePatch (capSpherePieceMap R a)
    (fun i j p hi hj => by
      cases i <;> cases j
      · rfl
      · exact capSphere_agree R a p hi hj
      · exact (capSphere_agree R a p hj hi).symm
      · rfl)
    (by
      apply eq_univ_of_forall; intro p
      have h : p.2 ∈ ⋃ b, TorusCompression.piece b := by rw [TorusCompression.piece_cover]; trivial
      obtain ⟨b, hb⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨b, hb⟩)
    (fun b => (TorusCompression.isClosed_piece b).preimage continuous_snd)
    (locallyFinite_of_finite _)

private theorem capSphereTrack_side (t : unitInterval) (p : CylinderSphere)
    (hs : p ∈ TorusCompression.piece true) :
    capSphereTrack R a (t, p) = (R.compression a.1 a.2).sphere p :=
  ContinuousMap.liftClosedCover_coe (S := capSpherePatch) (φ := capSpherePieceMap R a)
    (i := true) ⟨(t, p), hs⟩

private theorem capSphereTrack_cap (t : unitInterval) (p : CylinderSphere)
    (hc : p ∈ TorusCompression.piece false) :
    capSphereTrack R a (t, p) = row3UnfoldedCapHomotopy R a (t, p.val.1) :=
  ContinuousMap.liftClosedCover_coe (S := capSpherePatch) (φ := capSpherePieceMap R a)
    (i := false) ⟨(t, p), hc⟩

/-- Boundary-fixed relative homotopy from `(R.compression a.1 a.2).sphere` to the fold-free
collared sphere `(row3UnfoldedCollared R a).sphere`, fixing the entire torus side. -/
def row3UnfoldedCollaredHomotopy :
    (R.compression a.1 a.2).sphere.HomotopyRel (row3UnfoldedCollared R a).sphere
      (TorusCompression.piece true) where
  toHomotopy := {
    toContinuousMap := capSphereTrack R a
    map_zero_left := fun p => by
      rcases p.property with hs | hc
      · exact capSphereTrack_side R a 0 p hs
      · exact (capSphereTrack_cap R a 0 p hc).trans
          (((row3UnfoldedCapHomotopy R a).map_zero_left p.val.1).trans (compressionSphere_cap _ p hc).symm)
    map_one_left := fun p => by
      rcases p.property with hs | hc
      · exact (capSphereTrack_side R a 1 p hs).trans
          ((compressionSphere_side (R.compression a.1 a.2) p hs).trans
            (compressionSphere_side (row3UnfoldedCollared R a) p hs).symm)
      · exact (capSphereTrack_cap R a 1 p hc).trans
          (((row3UnfoldedCapHomotopy R a).map_one_left p.val.1).trans
            (compressionSphere_cap (row3UnfoldedCollared R a) p hc).symm) }
  prop' t p hp := capSphereTrack_side R a t p hp

variable {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1 / 7)

private theorem unfolded_small (hw : δ ≤ 1 / 7) : δ < 1 := hw.trans_lt (by norm_num)

private theorem unfolded_band_eq_collared (hw : δ ≤ 1 / 7) (b : Bool) (p : compressionBand δ b) :
    (row3UnfoldedCollared R a).sphere p = (row3CollaredCompression R a).sphere p := by
  rcases p.val.property with hs | hc
  · exact (compressionSphere_side (row3UnfoldedCollared R a) p hs).trans
      (compressionSphere_side (row3CollaredCompression R a) p hs).symm
  · have hρ := compressionBand_radius (unfolded_small hw) b p p.property
    have hd := compressionDepth_cap_band (unfolded_small hw) b p p.property hc
    have hpos : 0 < ‖(p.val.val.1 : ℂ)‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hρ
    have habs : |compressionDepth b p.val| ≤ δ := p.property
    have hinv : ‖(p.val.val.1 : ℂ)‖⁻¹ ≤ 8 / 7 := by linarith [(abs_le.mp habs).2, hd]
    have hmul : (1 : ℝ) ≤ (8 / 7) * ‖(p.val.val.1 : ℂ)‖ := by
      calc (1 : ℝ) = ‖(p.val.val.1 : ℂ)‖⁻¹ * ‖(p.val.val.1 : ℂ)‖ := (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hinv hpos.le
    have h78 : (7 : ℝ) / 8 ≤ ‖(p.val.val.1 : ℂ)‖ := by linarith
    rw [compressionSphere_cap _ p hc, compressionSphere_cap _ p hc,
      row3UnfoldedCollared_outer_read R a p.val.val.1 h78,
      row3CollaredCompression_read R a p.val.val.1 h78]

private def roundPatch (δ : ℝ) : Option Bool → Set (unitInterval × CylinderSphere)
  | none => Prod.snd ⁻¹' compressionExterior δ
  | some b => Prod.snd ⁻¹' compressionBand δ b

private theorem roundPatch_closed (δ : ℝ) (i : Option Bool) : IsClosed (roundPatch δ i) := by
  cases i
  · exact (compressionExterior_closed δ).preimage continuous_snd
  · exact (compressionBand_closed δ _).preimage continuous_snd

private theorem roundPatch_cover (δ : ℝ) : ⋃ i, roundPatch δ i = univ := by
  classical
  apply eq_univ_of_forall; intro q
  by_cases h : ∃ b : Bool, q.2 ∈ compressionBand δ b
  · obtain ⟨b, hb⟩ := h; exact mem_iUnion.mpr ⟨some b, hb⟩
  · exact mem_iUnion.mpr ⟨none, fun b => le_of_lt (lt_of_not_ge (fun hb : |compressionDepth b q.2| ≤ δ => h ⟨b, hb⟩))⟩

private def roundPatchMap : ∀ i : Option Bool, C(roundPatch δ i, Complement Q)
  | none => ⟨fun q => (row3UnfoldedCollared R a).sphere q.val.2,
      (row3UnfoldedCollared R a).sphere.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  | some b => (row3InwardRoundingBand R a hδ (unfolded_small hw) b).comp
      ⟨fun q => (q.val.1, ⟨q.val.2, q.property⟩),
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q => q.property)⟩

private def row3UnfoldedRoundTrack : C(unitInterval × CylinderSphere, Complement Q) :=
  ContinuousMap.liftClosedCover (roundPatch δ) (roundPatchMap R a hδ hw)
    (fun i j q hi hj => by
      cases i with
      | none =>
        cases j with
        | none => rfl
        | some b =>
          exact ((row3InwardRoundingBand_boundary R a hδ (unfolded_small hw) hw b q.1 ⟨q.2, hj⟩ (hi b)).trans
            (unfolded_band_eq_collared R a hw b ⟨q.2, hj⟩).symm).symm
      | some b =>
        cases j with
        | none =>
          exact (row3InwardRoundingBand_boundary R a hδ (unfolded_small hw) hw b q.1 ⟨q.2, hi⟩ (hj b)).trans
            (unfolded_band_eq_collared R a hw b ⟨q.2, hi⟩).symm
        | some c =>
          cases b <;> cases c
          · rfl
          · exact ((disjoint_left.mp (compressionBands_disjoint (unfolded_small hw))) hi hj).elim
          · exact ((disjoint_left.mp (compressionBands_disjoint (unfolded_small hw))) hj hi).elim
          · rfl)
    (roundPatch_cover δ) (roundPatch_closed δ) (locallyFinite_of_finite _)

private theorem row3UnfoldedRoundTrack_band (b : Bool) (t : unitInterval) (p : compressionBand δ b) :
    row3UnfoldedRoundTrack R a hδ hw (t, p) = row3InwardRoundingBand R a hδ (unfolded_small hw) b (t, p) :=
  ContinuousMap.liftClosedCover_coe (S := roundPatch δ) (φ := roundPatchMap R a hδ hw)
    (i := some b) ⟨(t, p), p.property⟩

private theorem row3UnfoldedRoundTrack_exterior (t : unitInterval) {p : CylinderSphere}
    (hp : p ∈ compressionExterior δ) :
    row3UnfoldedRoundTrack R a hδ hw (t, p) = (row3UnfoldedCollared R a).sphere p :=
  ContinuousMap.liftClosedCover_coe (S := roundPatch δ) (φ := roundPatchMap R a hδ hw)
    (i := none) ⟨(t, p), hp⟩

/-- The fold-free, one-sided rounded compression sphere on the literal `CylinderSphere`. -/
def row3UnfoldedRounded : C(CylinderSphere, Complement Q) :=
  (row3UnfoldedRoundTrack R a hδ hw).comp ⟨fun p => (1, p), continuous_const.prodMk continuous_id⟩

/-- One-sided rounding homotopy starting from the fold-free collared sphere, fixing the
entire torus side and band exterior. -/
def row3UnfoldedRoundedHomotopy :
    (row3UnfoldedCollared R a).sphere.HomotopyRel (row3UnfoldedRounded R a hδ hw)
      (TorusCompression.piece true ∪ compressionExterior δ) where
  toHomotopy := {
    toContinuousMap := row3UnfoldedRoundTrack R a hδ hw
    map_zero_left := fun p => by
      classical
      by_cases h : ∃ b : Bool, p ∈ compressionBand δ b
      · obtain ⟨b, hb⟩ := h
        exact (row3UnfoldedRoundTrack_band R a hδ hw b 0 ⟨p, hb⟩).trans
          ((row3InwardRoundingBand_initial R a hδ (unfolded_small hw) hw b ⟨p, hb⟩).trans
            (unfolded_band_eq_collared R a hw b ⟨p, hb⟩).symm)
      · exact row3UnfoldedRoundTrack_exterior R a hδ hw 0
          (fun b => le_of_lt (lt_of_not_ge fun hb : |compressionDepth b p| ≤ δ => h ⟨b, hb⟩))
    map_one_left := fun _ => rfl }
  prop' t p hp := by
    classical
    rcases hp with hside | hext
    · by_cases h : ∃ b : Bool, p ∈ compressionBand δ b
      · obtain ⟨b, hb⟩ := h
        exact (row3UnfoldedRoundTrack_band R a hδ hw b t ⟨p, hb⟩).trans
          ((row3InwardRoundingBand_fixed_side R a hδ (unfolded_small hw) b t ⟨p, hb⟩ hside).trans
            (unfolded_band_eq_collared R a hw b ⟨p, hb⟩).symm)
      · exact row3UnfoldedRoundTrack_exterior R a hδ hw t
          (fun b => le_of_lt (lt_of_not_ge fun hb : |compressionDepth b p| ≤ δ => h ⟨b, hb⟩))
    · exact row3UnfoldedRoundTrack_exterior R a hδ hw t hext

/-- Composed relative homotopy from `(R.compression a.1 a.2).sphere` to `row3UnfoldedRounded`,
fixing the entire torus side and both rims pointwise. -/
def row3UnfoldedRoundedFromOriginal :
    (R.compression a.1 a.2).sphere.HomotopyRel (row3UnfoldedRounded R a hδ hw)
      (TorusCompression.piece true) :=
  (row3UnfoldedCollaredHomotopy R a).trans {
    toHomotopy := (row3UnfoldedRoundedHomotopy R a hδ hw).toHomotopy
    prop' t p hp := (row3UnfoldedRoundedHomotopy R a hδ hw).prop' t p (Or.inl hp) }

/-- Explicit relative homotopy from the previously proved `row3InwardRounded` to
`row3UnfoldedRounded`, composing directly with `row3InwardRoundedFromOriginal`. -/
def row3UnfoldedRoundedFromInward :
    (row3InwardRounded R a hδ hw).HomotopyRel (row3UnfoldedRounded R a hδ hw)
      (TorusCompression.piece true) :=
  (row3InwardRoundedFromOriginal R a hδ hw).symm.trans (row3UnfoldedRoundedFromOriginal R a hδ hw)

/-- Literal `Row3WhitneyDual.from_compression` homotopy type for the unfolded rounded sphere. -/
theorem row3UnfoldedRounded_from_compression :
    (R.compression a.1 a.2).sphere.Homotopic (row3UnfoldedRounded R a hδ hw) :=
  ⟨(row3UnfoldedRoundedFromOriginal R a hδ hw).toHomotopy⟩

/-- Exact evaluation of `row3UnfoldedRounded` along every meridian `s ∈ [-δ, 1/3]`,
crossing both the seam `s = 0` and the radius-7/8 cap cut-off `s = 1/7`! -/
theorem row3UnfoldedRounded_meridian (b : Bool) (θ s : ℝ) (hlo : -δ ≤ s) (hhi : s ≤ 1 / 3) :
    ∃ h : unfoldedRoundingRead (R.compression a.1 a.2).phase δ b (θ, s) ∈ row3InwardStrip,
      row3UnfoldedRounded R a hδ hw (compressionMeridian (Circle.exp θ) b s) =
        row3InwardStripMap Q a ⟨unfoldedRoundingRead (R.compression a.1 a.2).phase δ b (θ, s), h⟩ := by
  let β := (R.compression a.1 a.2).phase
  let p := compressionMeridian (Circle.exp θ) b s
  refine ⟨unfoldedRoundingRead_mem_strip β hδ b θ hhi, ?_⟩
  by_cases hband : |s| ≤ δ
  · obtain ⟨hp, heq⟩ := inwardRoundingRead_eq_sample β θ s (unfolded_small hw) b hband
    refine (row3UnfoldedRoundTrack_band R a hδ hw b 1 ⟨p, hp⟩).trans ?_
    apply congrArg (row3InwardStripMap Q a); apply Subtype.ext
    exact heq.trans (unfoldedRoundingRead_eq_inward β hδ b θ (by linarith [(abs_le.mp hband).2])).symm
  · have hgt : δ < s := by
      have hnot := not_le.mp hband
      rcases le_total 0 s with hs0 | hs0
      · rwa [abs_of_nonneg hs0] at hnot
      · rw [abs_of_nonpos hs0] at hnot; linarith
    have hpos : 0 < 1 + s := by linarith
    have hcap : p ∈ TorusCompression.piece false := compressionMeridian_caps (Circle.exp θ) b (by linarith)
    have hnorm : ‖(p.val.1 : ℂ)‖ = (1 + s)⁻¹ := by
      change ‖(1 + max s 0)⁻¹ • (Circle.exp θ : ℂ)‖ = _
      rw [max_eq_left (by linarith), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        Circle.norm_coe, mul_one]
    have hlo34 : 3 / 4 ≤ ‖(p.val.1 : ℂ)‖ := by
      rw [hnorm, le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 4) hpos]; linarith
    have hext : p ∈ compressionExterior δ := by
      intro c
      by_cases hc : c = b
      · subst hc
        rw [compressionDepth_meridian (Circle.exp θ) c ⟨by linarith, by linarith⟩,
          abs_of_nonneg (by linarith)]
        exact hgt.le
      · have hdb : compressionDepth b p = s :=
          compressionDepth_meridian (Circle.exp θ) b ⟨by linarith, by linarith⟩
        have hhb : compressionHeight b p = 0 := by
          have h12 : (1 : ℝ) / 2 ≤ ‖(p.val.1 : ℂ)‖ := by linarith
          unfold compressionDepth at hdb
          rw [max_eq_left h12, hnorm, inv_inv] at hdb
          linarith
        have hsum : compressionHeight b p + compressionHeight c p = 1 := by
          cases b <;> cases c <;> simp [compressionHeight] at hc ⊢ <;> ring
        have hne : compressionHeight c p = 1 := by linarith
        have hinv : (max ‖(p.val.1 : ℂ)‖ (1 / 2))⁻¹ ≤ 2 :=
          (inv_anti₀ (by norm_num) (le_max_right _ _)).trans (by norm_num)
        have hd : compressionDepth c p ≤ -1 := by unfold compressionDepth; rw [hne]; linarith
        rw [abs_of_nonpos (by linarith)]; linarith
    obtain ⟨hm, hcol⟩ := row3UnfoldedCollared_collar_read R a p.val.1 hlo34
    refine (row3UnfoldedRoundTrack_exterior R a hδ hw 1 hext).trans ((compressionSphere_cap _ p hcap).trans (hcol.trans ?_))
    apply congrArg (row3InwardStripMap Q a); apply Subtype.ext
    change (unfoldR1 ‖(p.val.1 : ℂ)‖ • (‖(p.val.1 : ℂ)‖⁻¹ • (p.val.1 : ℂ)),
      unfoldR2 ‖(p.val.1 : ℂ)‖ • (β : ℂ)) = unfoldedRoundingRead β δ b (θ, s)
    have hv : inwardPositive δ s = s := by
      unfold inwardPositive
      rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith)), mul_one]
    have hdir : ‖(p.val.1 : ℂ)‖⁻¹ • (p.val.1 : ℂ) = (Circle.exp θ : ℂ) := by
      rw [hnorm]
      change ((1 + s)⁻¹)⁻¹ • ((1 + max s 0)⁻¹ • (Circle.exp θ : ℂ)) = _
      rw [max_eq_left (by linarith), inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    unfold unfoldedRoundingRead; dsimp only
    rw [hv, hdir, hnorm]
    simp [roundingAngle, compressionPhase_zero]

end Poincare4D.A9A
