import GPLRow3InwardRoundingBand

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.Thm51Rows34
open R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private def inwardPatch (δ : ℝ) : Option Bool → Set (unitInterval × CylinderSphere)
  | none => Prod.snd ⁻¹' compressionExterior δ
  | some b => Prod.snd ⁻¹' compressionBand δ b

private theorem inwardPatch_closed (δ : ℝ) (i : Option Bool) : IsClosed (inwardPatch δ i) := by
  cases i
  · exact (compressionExterior_closed δ).preimage continuous_snd
  · exact (compressionBand_closed δ _).preimage continuous_snd

private theorem inwardPatch_cover (δ : ℝ) : ⋃ i, inwardPatch δ i = univ := by
  classical
  apply eq_univ_of_forall
  intro q
  by_cases h : ∃ b : Bool, q.2 ∈ compressionBand δ b
  · obtain ⟨b,hb⟩ := h
    exact mem_iUnion.mpr ⟨some b,hb⟩
  · exact mem_iUnion.mpr ⟨none, fun b => le_of_lt (lt_of_not_ge
      (fun hb : |compressionDepth b q.2| ≤ δ => h ⟨b,hb⟩))⟩

variable {Q : LevelTree} (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
variable {δ : ℝ} (hδ : 0 < δ) (hwidth : δ ≤ 1 / 7)

private theorem inwardSmall (hwidth : δ ≤ 1 / 7) : δ < 1 :=
  hwidth.trans_lt (by norm_num)

private def inwardPatchMap : ∀ i : Option Bool, C(inwardPatch δ i, Complement Q)
  | none => ⟨fun q => (row3CollaredCompression R a).sphere q.val.2,
      (row3CollaredCompression R a).sphere.continuous.comp
        (continuous_snd.comp continuous_subtype_val)⟩
  | some b => (row3InwardRoundingBand R a hδ (inwardSmall hwidth) b).comp
      ⟨fun q => (q.val.1, ⟨q.val.2,q.property⟩),
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun q => q.property))⟩

private theorem inwardPatch_compatible (i j : Option Bool) (q : unitInterval × CylinderSphere)
    (hi : q ∈ inwardPatch δ i) (hj : q ∈ inwardPatch δ j) :
    inwardPatchMap R a hδ hwidth i ⟨q,hi⟩ = inwardPatchMap R a hδ hwidth j ⟨q,hj⟩ := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b =>
      exact (row3InwardRoundingBand_boundary R a hδ (inwardSmall hwidth) hwidth b
        q.1 ⟨q.2,hj⟩ (hi b)).symm
  | some b =>
    cases j with
    | none =>
      exact row3InwardRoundingBand_boundary R a hδ (inwardSmall hwidth) hwidth b
        q.1 ⟨q.2,hi⟩ (hj b)
    | some c =>
      cases b <;> cases c
      · rfl
      · exact ((Set.disjoint_left.mp (compressionBands_disjoint (inwardSmall hwidth))) hi hj).elim
      · exact ((Set.disjoint_left.mp (compressionBands_disjoint (inwardSmall hwidth))) hj hi).elim
      · rfl

/-- Jointly continuous one-sided rounding on the literal cylinder sphere. -/
def row3InwardRoundingTrack : C(unitInterval × CylinderSphere, Complement Q) :=
  ContinuousMap.liftClosedCover (inwardPatch δ) (inwardPatchMap R a hδ hwidth)
    (inwardPatch_compatible R a hδ hwidth) (inwardPatch_cover δ) (inwardPatch_closed δ)
    (locallyFinite_of_finite _)

theorem row3InwardRoundingTrack_band (b : Bool) (t : unitInterval) (p : compressionBand δ b) :
    row3InwardRoundingTrack R a hδ hwidth (t,p) =
      row3InwardRoundingBand R a hδ (inwardSmall hwidth) b (t,p) :=
  ContinuousMap.liftClosedCover_coe (S := inwardPatch δ) (φ := inwardPatchMap R a hδ hwidth)
    (i := some b) ⟨(t,p),p.property⟩

theorem row3InwardRoundingTrack_exterior (t : unitInterval) {p : CylinderSphere}
    (hp : p ∈ compressionExterior δ) :
    row3InwardRoundingTrack R a hδ hwidth (t,p) = (row3CollaredCompression R a).sphere p :=
  ContinuousMap.liftClosedCover_coe (S := inwardPatch δ) (φ := inwardPatchMap R a hδ hwidth)
    (i := none) ⟨(t,p),hp⟩

theorem row3InwardRoundingTrack_initial (p : CylinderSphere) :
    row3InwardRoundingTrack R a hδ hwidth (0,p) = (row3CollaredCompression R a).sphere p := by
  classical
  by_cases h : ∃ b : Bool, p ∈ compressionBand δ b
  · obtain ⟨b,hb⟩ := h
    exact (row3InwardRoundingTrack_band R a hδ hwidth b 0 ⟨p,hb⟩).trans
      (row3InwardRoundingBand_initial R a hδ (inwardSmall hwidth) hwidth b ⟨p,hb⟩)
  · exact row3InwardRoundingTrack_exterior R a hδ hwidth 0
      (fun b => le_of_lt (lt_of_not_ge (fun hb : |compressionDepth b p| ≤ δ => h ⟨b,hb⟩)))

theorem row3InwardRoundingTrack_side (t : unitInterval) {p : CylinderSphere}
    (hside : p ∈ TorusCompression.piece true) :
    row3InwardRoundingTrack R a hδ hwidth (t,p) = (row3CollaredCompression R a).sphere p := by
  classical
  by_cases h : ∃ b : Bool, p ∈ compressionBand δ b
  · obtain ⟨b,hb⟩ := h
    exact (row3InwardRoundingTrack_band R a hδ hwidth b t ⟨p,hb⟩).trans
      (row3InwardRoundingBand_fixed_side R a hδ (inwardSmall hwidth) b t ⟨p,hb⟩ hside)
  · exact row3InwardRoundingTrack_exterior R a hδ hwidth t
      (fun b => le_of_lt (lt_of_not_ge (fun hb : |compressionDepth b p| ≤ δ => h ⟨b,hb⟩)))

/-- The terminal same-source map into the original finite complement. -/
def row3InwardRounded : C(CylinderSphere, Complement Q) :=
  (row3InwardRoundingTrack R a hδ hwidth).comp
    ⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩

theorem row3InwardRounded_band (b : Bool) (p : compressionBand δ b) :
    row3InwardRounded R a hδ hwidth p =
      row3InwardRoundingBand R a hδ (inwardSmall hwidth) b (1,p) :=
  row3InwardRoundingTrack_band R a hδ hwidth b 1 p

/-- The new homotopy fixes the entire torus side and the exterior
of the two closed rounding bands. -/
def row3InwardRoundedHomotopy :
    (row3CollaredCompression R a).sphere.HomotopyRel (row3InwardRounded R a hδ hwidth)
      (TorusCompression.piece true ∪ compressionExterior δ) where
  toHomotopy := {
    toContinuousMap := row3InwardRoundingTrack R a hδ hwidth
    map_zero_left := row3InwardRoundingTrack_initial R a hδ hwidth
    map_one_left := fun _ => rfl }
  prop' t p hp := hp.elim (row3InwardRoundingTrack_side R a hδ hwidth t)
    (row3InwardRoundingTrack_exterior R a hδ hwidth t)

/-- Compose with the accepted cap homotopy on the same original
sphere, keeping both rims and the whole original side fixed. -/
def row3InwardRoundedFromOriginal :
    (R.compression a.1 a.2).sphere.HomotopyRel (row3InwardRounded R a hδ hwidth)
      (TorusCompression.piece true) :=
  (row3CollaredCompressionHomotopy R a).trans {
    toHomotopy := (row3InwardRoundedHomotopy R a hδ hwidth).toHomotopy
    prop' t p hp := row3InwardRoundingTrack_side R a hδ hwidth t hp }

/-- The literal homotopy field used by the Row3-to-Row4 consumer. -/
theorem row3InwardRounded_from_compression :
    (R.compression a.1 a.2).sphere.Homotopic (row3InwardRounded R a hδ hwidth) :=
  ⟨(row3InwardRoundedFromOriginal R a hδ hwidth).toHomotopy⟩

end Poincare4D.Thm51Rows34
