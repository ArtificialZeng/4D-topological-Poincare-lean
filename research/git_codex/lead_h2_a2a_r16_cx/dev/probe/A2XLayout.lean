import A2XFitted

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def fittedAt (h : E1SelectionR2 w) (i : ℕ) : FittedPatches w i :=
  Classical.choice (fittedPatches_nonempty w i (h.1.2.2.1 i).1 (h.1.2.2.1 i).2.1)

/-- Attach a compact carrier to an actual marked collar piece. The
pre-rounding marks and their chart are the given piece's product marks. -/
def enlargeMarked (A : RelTriad U) (B : Set (W U)) (hB : IsCompact B) : RelTriad U :=
  { A with
    carrier := B ∪ A.carrier
    compact := hB.union A.compact
    lower_in := A.lower_in.trans subset_union_right
    upper_in := A.upper_in.trans subset_union_right
    side_in := A.side_in.trans subset_union_right }

namespace FittedPatches

variable (D : FittedPatches w i) (hfm : w.first i ≤ w.middle i) (hmf : w.middle i ≤ w.finish i)

def Yimage : C(w.Y i, W U) :=
  D.track.comp ⟨fun x => (1,⟨x.val, forward_Y_in_whole i hmf x.property⟩),
    continuous_const.prodMk (continuous_subtype_val.subtype_mk _)⟩

def Qimage : C(w.Q i, W U) :=
  D.track.comp ⟨fun x => (1,⟨x.val, forward_Q_in_whole i hfm x.property⟩),
    continuous_const.prodMk (continuous_subtype_val.subtype_mk _)⟩

def wholeImage : C(w.whole i, W U) :=
  D.track.comp ⟨fun x => (1,x), continuous_const.prodMk continuous_id⟩

theorem compact_Yimage : IsCompact (range (D.Yimage hmf)) := by
  let : CompactSpace (w.Y i) :=
    isCompact_iff_compactSpace.mp (tail_shell_compact O (w.first i) (w.middle i))
  exact isCompact_range (D.Yimage hmf).continuous

theorem compact_Qimage : IsCompact (range (D.Qimage hfm)) := by
  let : CompactSpace (w.Q i) :=
    isCompact_iff_compactSpace.mp (tail_shell_compact O (w.middle i) (w.finish i))
  exact isCompact_range (D.Qimage hfm).continuous

theorem compact_wholeImage : IsCompact (range D.wholeImage) := by
  let : CompactSpace (w.whole i) :=
    isCompact_iff_compactSpace.mp (tail_shell_compact O (w.first i) (w.finish i))
  exact isCompact_range D.wholeImage.continuous

theorem triad_union_carrier (A B : Set (P ⊕ U)) (hA : IsCompact A) (hB : IsCompact B) :
    (D.triad (A ∪ B) (hA.union hB)).carrier = (D.triad A hA).carrier ∪ (D.triad B hB).carrier := by
  change (boundaryCollar U).map '' ((A ∪ B) ×ˢ Icc collarZero D.depth) = _
  rw [union_prod, image_union]
  rfl

def Yplus : RelTriad U :=
  enlargeMarked (D.triad (D.yAway ∪ D.yToward) (D.yAway_compact.union D.yToward_compact))
    (range (D.Yimage hmf)) (D.compact_Yimage hmf)

def Qplus : RelTriad U :=
  enlargeMarked (D.triad (D.qAway ∪ D.qToward) (D.qAway_compact.union D.qToward_compact))
    (range (D.Qimage hfm)) (D.compact_Qimage hfm)

def Z : RelTriad U :=
  enlargeMarked (D.triad ((D.yAway ∪ D.yToward) ∪ (D.qAway ∪ D.qToward))
    ((D.yAway_compact.union D.yToward_compact).union (D.qAway_compact.union D.qToward_compact)))
    (range D.wholeImage) D.compact_wholeImage

theorem Yplus_carrier :
    (D.Yplus hmf).carrier = range (D.Yimage hmf) ∪ D.Yslabs.carrier := by
  change _ ∪ (D.triad (D.yAway ∪ D.yToward) _).carrier = _
  rw [D.triad_union_carrier _ _ D.yAway_compact D.yToward_compact]
  rfl

theorem Qplus_carrier :
    (D.Qplus hfm).carrier = range (D.Qimage hfm) ∪ D.Qslabs.carrier := by
  change _ ∪ (D.triad (D.qAway ∪ D.qToward) _).carrier = _
  rw [D.triad_union_carrier _ _ D.qAway_compact D.qToward_compact]
  rfl

theorem Z_carrier :
    D.Z.carrier = range D.wholeImage ∪ (D.Yslabs.carrier ∪ D.Qslabs.carrier) := by
  change _ ∪ (D.triad ((D.yAway ∪ D.yToward) ∪ (D.qAway ∪ D.qToward)) _).carrier = _
  rw [D.triad_union_carrier _ _ (D.yAway_compact.union D.yToward_compact)
    (D.qAway_compact.union D.qToward_compact),
    D.triad_union_carrier _ _ D.yAway_compact D.yToward_compact,
    D.triad_union_carrier _ _ D.qAway_compact D.qToward_compact]
  rfl

theorem wholeImage_eq_union :
    range D.wholeImage = range (D.Yimage hmf) ∪ range (D.Qimage hfm) := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    by_cases hx : x.val ∈ interior (tail w (w.middle i))
    · exact Or.inr ⟨⟨x.val,interior_subset hx,x.property.2⟩,rfl⟩
    · exact Or.inl ⟨⟨x.val,x.property.1,hx⟩,rfl⟩
  · rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact ⟨⟨x.val,forward_Y_in_whole i hmf x.property⟩,rfl⟩
    · exact ⟨⟨x.val,forward_Q_in_whole i hfm x.property⟩,rfl⟩

theorem Z_carrier_eq_Yplus_union_Qplus :
    D.Z.carrier = (D.Yplus hmf).carrier ∪ (D.Qplus hfm).carrier := by
  rw [Z_carrier, D.wholeImage_eq_union hfm hmf, Yplus_carrier, Qplus_carrier]
  ac_rfl

end FittedPatches

/-- Only the first three fields are used by A2. The final two fields
accept the triads to be supplied by the later B/X constructions. -/
def layoutOf (h : E1SelectionR2 w) (B X : ℕ → RelTriad U) : Layout w where
  Yplus i := (fittedAt h i).Yplus (h.1.2.2.1 i).2.1.le
  Qplus i := (fittedAt h i).Qplus (h.1.2.2.1 i).1.le
  Z i := (fittedAt h i).Z
  B := B
  X := X

/-- A complete pre-rounding layout for the A2 leaf. The slots unused by
A2 carry existing actual product pieces in this standalone witness. -/
def a2Layout (h : E1SelectionR2 w) : Layout w :=
  layoutOf h (fun i => (fittedAt h i).Yslabs.away) (fun i => (fittedAt h i).Qslabs.toward)

def actualSlabLayout (h : E1SelectionR2 w) (L : Layout w) : SlabLayout L where
  collar := boundaryCollar U
  Yslabs i := (fittedAt h i).Yslabs
  Qslabs i := (fittedAt h i).Qslabs

/-- T2. The actual common push on every one of the chosen marked
windows, using the frozen slab layout and the accepted collar. -/
def actualSlabPush (h : E1SelectionR2 w) (L : Layout w) (i : ℕ) :
    SlabPushR2 (actualSlabLayout h L) i :=
  (fittedAt h i).push _ rfl (h.1.2.2.1 i).1.le (h.1.2.2.1 i).2.1.le

theorem actualSlabPush_Ymap (h : E1SelectionR2 w) (L : Layout w) (i : ℕ) :
    (actualSlabPush h L i).Ymap = (fittedAt h i).Yimage (h.1.2.2.1 i).2.1.le := rfl

theorem actualSlabPush_Qmap (h : E1SelectionR2 w) (L : Layout w) (i : ℕ) :
    (actualSlabPush h L i).Qmap = (fittedAt h i).Qimage (h.1.2.2.1 i).1.le := rfl

end Poincare4D.A2X
