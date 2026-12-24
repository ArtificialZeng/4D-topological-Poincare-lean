import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.TwoSideDoubling

noncomputable section

/-! A literal spatial double of all three attaching coordinates. The inside
map may mix every coordinate. Ordinary IoD is used only after these actual
closed sides have been extended to real coordinates. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyIndexThree
open Set Topology Function EdwardsKirbyRelativeHandle EdwardsKirbyMultiHandle CylinderImageStrip
open scoped ContinuousMap

abbrev SideTriple := SidePair × Side
abbrev ThreeSide (X : Type*) := SideTriple × X

def attachingBoundary (b : SideTriple) : Prop :=
  (|(b.1.1 : ℝ)| = 1 ∨ |(b.1.2 : ℝ)| = 1) ∨ |(b.2 : ℝ)| = 1

private def boxSize (b : (ℝ × ℝ) × ℝ) : ℝ := max (max |b.1.1| |b.1.2|) |b.2|
private theorem continuous_boxSize : Continuous boxSize :=
  (continuous_fst.fst.abs.max continuous_fst.snd.abs).max continuous_snd.abs

private def clamp : C(ℝ, Side) :=
  ⟨projIcc (-1 : ℝ) 1 (by norm_num), continuous_projIcc⟩
private theorem clamp_val {b : ℝ} (hb : |b| ≤ 1) : (clamp b : ℝ) = b := by
  simp only [clamp, ContinuousMap.coe_mk,
    projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (abs_le.mp hb)]
private theorem sideTriple_bound (b : SideTriple) :
    boxSize (((b.1.1 : ℝ), (b.1.2 : ℝ)), (b.2 : ℝ)) ≤ 1 :=
  max_le (max_le (abs_le.mpr b.1.1.property) (abs_le.mpr b.1.2.property))
    (abs_le.mpr b.2.property)

variable {X : Type*} [TopologicalSpace X]

def includeThreeCylinderTarget : C(ℝ × ThreeSide X, ℝ × (((ℝ × ℝ) × ℝ) × X)) :=
  ⟨fun p => (p.1, ((((p.2.1.1.1 : ℝ), (p.2.1.1.2 : ℝ)), (p.2.1.2 : ℝ)), p.2.2)),
    by fun_prop⟩
private theorem injective_includeThreeCylinderTarget :
    Injective (includeThreeCylinderTarget (X := X)) := by
  intro p q h
  apply Prod.ext
  · exact congrArg (fun r : ℝ × (((ℝ × ℝ) × ℝ) × X) => r.1) h
  · apply Prod.ext
    · exact Prod.ext (Prod.ext (Subtype.ext (congrArg (fun p => p.2.1.1.1) h))
      (Subtype.ext (congrArg (fun p => p.2.1.1.2) h)))
        (Subtype.ext (congrArg (fun p => p.2.1.2) h))
    · exact congrArg (fun p => p.2.2) h

private def normalizeThree :
    C(Segment × (((ℝ × ℝ) × ℝ) × X), Segment × ThreeSide X) :=
  ⟨fun p => (p.1, (((clamp p.2.1.1.1, clamp p.2.1.1.2), clamp p.2.1.2), p.2.2)),
    by fun_prop⟩

def FixesThreeSides (h : C(Segment × ThreeSide X, ℝ × ThreeSide X)) : Prop :=
  ∀ p, attachingBoundary p.2.1 → h p = ((p.1 : ℝ), p.2)
private def doubleThreeValue (h : C(Segment × ThreeSide X, ℝ × ThreeSide X))
    (p : Segment × (((ℝ × ℝ) × ℝ) × X)) : ℝ × (((ℝ × ℝ) × ℝ) × X) :=
  if boxSize p.2.1 ≤ 1 then includeThreeCylinderTarget (h (normalizeThree p))
  else ((p.1 : ℝ), p.2)

private theorem doubleThree_edge (h : C(Segment × ThreeSide X, ℝ × ThreeSide X))
    (hfix : FixesThreeSides h) (p : Segment × (((ℝ × ℝ) × ℝ) × X))
    (hp : boxSize p.2.1 = 1) :
    includeThreeCylinderTarget (h (normalizeThree p)) = ((p.1 : ℝ), p.2) := by
  have hb := max_le_iff.mp hp.le
  have hb' := max_le_iff.mp hb.1
  have he : attachingBoundary (normalizeThree p).2.1 := by
    change (|(clamp p.2.1.1.1 : ℝ)| = 1 ∨ |(clamp p.2.1.1.2 : ℝ)| = 1) ∨
      |(clamp p.2.1.2 : ℝ)| = 1
    rw [clamp_val hb'.1, clamp_val hb'.2, clamp_val hb.2]
    rcases le_total (max |p.2.1.1.1| |p.2.1.1.2|) |p.2.1.2| with h | h
    · exact Or.inr (by simpa only [boxSize, max_eq_right h] using hp)
    · apply Or.inl
      have hp' : max |p.2.1.1.1| |p.2.1.1.2| = 1 := by
        simpa only [boxSize, max_eq_left h] using hp
      rcases le_total |p.2.1.1.1| |p.2.1.1.2| with h' | h'
      · exact Or.inr (by simpa only [max_eq_right h'] using hp')
      · exact Or.inl (by simpa only [max_eq_left h'] using hp')
  rw [hfix _ he]
  change ((p.1 : ℝ), ((((clamp p.2.1.1.1 : ℝ), (clamp p.2.1.1.2 : ℝ)),
    (clamp p.2.1.2 : ℝ)), p.2.2)) = _
  rw [clamp_val hb'.1, clamp_val hb'.2, clamp_val hb.2]

/-- Constructed identity extension across the full cube boundary. -/
def doubleThreeCylinder (h : C(Segment × ThreeSide X, ℝ × ThreeSide X))
    (hfix : FixesThreeSides h) :
    C(Segment × (((ℝ × ℝ) × ℝ) × X), ℝ × (((ℝ × ℝ) × ℝ) × X)) :=
  ⟨doubleThreeValue h,
    (includeThreeCylinderTarget.continuous.comp (h.continuous.comp normalizeThree.continuous)).if_le
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (continuous_boxSize.comp (continuous_fst.comp continuous_snd)) continuous_const
      (doubleThree_edge h hfix)⟩

theorem doubleThreeCylinder_on_original
    (h : C(Segment × ThreeSide X, ℝ × ThreeSide X)) (hfix : FixesThreeSides h)
    (p : Segment × ThreeSide X) :
    doubleThreeCylinder h hfix
      (p.1, ((((p.2.1.1.1 : ℝ), (p.2.1.1.2 : ℝ)), (p.2.1.2 : ℝ)), p.2.2)) =
      includeThreeCylinderTarget (h p) := by
  have hb := sideTriple_bound p.2.1
  change doubleThreeValue h _ = _
  rw [doubleThreeValue, ite_eq_left hb]
  congr 2
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact Prod.ext (Prod.ext
      (Subtype.ext (clamp_val (max_le_iff.mp (max_le_iff.mp hb).1).1))
      (Subtype.ext (clamp_val (max_le_iff.mp (max_le_iff.mp hb).1).2)))
        (Subtype.ext (clamp_val (max_le_iff.mp hb).2))
    · rfl

theorem injective_doubleThreeCylinder
    (h : C(Segment × ThreeSide X, ℝ × ThreeSide X))
    (hinj : Injective h) (hfix : FixesThreeSides h) :
    Injective (doubleThreeCylinder h hfix) := by
  intro p q hpq
  change doubleThreeValue h p = doubleThreeValue h q at hpq
  unfold doubleThreeValue at hpq
  split_ifs at hpq with hp hq hq
  · have he := hinj (injective_includeThreeCylinderTarget hpq)
    apply Prod.ext
    · exact congrArg (fun r : Segment × ThreeSide X => r.1) he
    · apply Prod.ext
      · have hb := congrArg (fun r : Segment × ThreeSide X =>
            (((r.2.1.1.1 : ℝ), (r.2.1.1.2 : ℝ)), (r.2.1.2 : ℝ))) he
        change (((clamp p.2.1.1.1 : ℝ), (clamp p.2.1.1.2 : ℝ)), (clamp p.2.1.2 : ℝ)) =
          (((clamp q.2.1.1.1 : ℝ), (clamp q.2.1.1.2 : ℝ)), (clamp q.2.1.2 : ℝ)) at hb
        rwa [clamp_val (max_le_iff.mp (max_le_iff.mp hp).1).1,
          clamp_val (max_le_iff.mp (max_le_iff.mp hp).1).2, clamp_val (max_le_iff.mp hp).2,
          clamp_val (max_le_iff.mp (max_le_iff.mp hq).1).1,
          clamp_val (max_le_iff.mp (max_le_iff.mp hq).1).2, clamp_val (max_le_iff.mp hq).2] at hb
      · exact congrArg (fun r : Segment × ThreeSide X => r.2.2) he
  · have hb := sideTriple_bound (h (normalizeThree p)).2.1
    have he := congrArg (fun r : ℝ × (((ℝ × ℝ) × ℝ) × X) => r.2.1) hpq
    exact False.elim (hq (by rw [← he]; exact hb))
  · have hb := sideTriple_bound (h (normalizeThree q)).2.1
    have he := congrArg (fun r : ℝ × (((ℝ × ℝ) × ℝ) × X) => r.2.1) hpq
    exact False.elim (hp (by rw [he]; exact hb))
  · apply Prod.ext
    · exact Subtype.ext (congrArg (fun r : ℝ × (((ℝ × ℝ) × ℝ) × X) => r.1) hpq)
    · exact congrArg (fun r : ℝ × (((ℝ × ℝ) × ℝ) × X) => r.2) hpq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E X]
include E

/-- Relative openness, including every edge and corner, comes from actual
spatial doubling and native boundaryless IoD. -/
theorem isOpen_image_sourceInterior_threeSides
    (h : C(Segment × ThreeSide X, ℝ × ThreeSide X))
    (hinj : Injective h) (hfix : FixesThreeSides h) :
    IsOpen (h '' sourceInterior (ThreeSide X)) := by
  let : ChartedSpace (((ℝ × ℝ) × ℝ) × E) (((ℝ × ℝ) × ℝ) × X) :=
    inferInstanceAs (ChartedSpace (ModelProd (ModelProd (ModelProd ℝ ℝ) ℝ) E)
      (((ℝ × ℝ) × ℝ) × X))
  have hopen := CylinderInteriorOpen.isOpen_image_sourceInterior (E := ((ℝ × ℝ) × ℝ) × E)
    (doubleThreeCylinder h hfix) (injective_doubleThreeCylinder h hinj hfix)
  have heq : h '' sourceInterior (ThreeSide X) =
      includeThreeCylinderTarget ⁻¹' (doubleThreeCylinder h hfix ''
        sourceInterior (((ℝ × ℝ) × ℝ) × X)) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ((((p.2.1.1.1 : ℝ), (p.2.1.1.2 : ℝ)), (p.2.1.2 : ℝ)), p.2.2)),
        hp, doubleThreeCylinder_on_original h hfix p⟩
    · rintro ⟨p, hp, he⟩
      by_cases hb : boxSize p.2.1 ≤ 1
      · let q : Segment × ThreeSide X :=
          (p.1, (((⟨p.2.1.1.1, abs_le.mp (max_le_iff.mp (max_le_iff.mp hb).1).1⟩,
            ⟨p.2.1.1.2, abs_le.mp (max_le_iff.mp (max_le_iff.mp hb).1).2⟩),
            ⟨p.2.1.2, abs_le.mp (max_le_iff.mp hb).2⟩), p.2.2))
        exact ⟨q, hp, injective_includeThreeCylinderTarget
          ((doubleThreeCylinder_on_original h hfix q).symm.trans he)⟩
      · change doubleThreeValue h p = includeThreeCylinderTarget y at he
        rw [doubleThreeValue, ite_eq_right hb] at he
        have hs := congrArg (fun r : ℝ × (((ℝ × ℝ) × ℝ) × X) => r.2.1) he
        exact False.elim (hb (by rw [hs]; exact sideTriple_bound y.2.1))
  rw [heq]
  exact hopen.preimage includeThreeCylinderTarget.continuous

theorem isOpen_range_threeSide_selfMap (f : C(ThreeSide X, ThreeSide X))
    (hinj : Injective f) (hfix : ∀ p, attachingBoundary p.1 → f p = p) :
    IsOpen (range f) := by
  let h : C(Segment × ThreeSide X, ℝ × ThreeSide X) :=
    ⟨fun p => ((p.1 : ℝ), f p.2), by fun_prop⟩
  have hi : Injective h := by
    intro p q hpq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (hinj (congrArg Prod.snd hpq))
  have hfix' : FixesThreeSides h := by
    intro p hp
    change ((p.1 : ℝ), f p.2) = ((p.1 : ℝ), p.2)
    rw [hfix p.2 hp]
  have hopen := isOpen_image_sourceInterior_threeSides (E := E) h hi hfix'
  have heq : range f = (fun y : ThreeSide X => ((0 : ℝ), y)) ⁻¹'
      (h '' sourceInterior (ThreeSide X)) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(⟨0, by constructor <;> norm_num⟩, p), by constructor <;> norm_num, rfl⟩
    · rintro ⟨p, _, hp⟩
      exact ⟨p.2, congrArg Prod.snd hp⟩
  rw [heq]
  exact hopen.preimage (continuous_const.prodMk continuous_id)

theorem surjective_threeSide_selfMap [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (f : C(ThreeSide X, ThreeSide X)) (hinj : Injective f)
    (hfix : ∀ p, attachingBoundary p.1 → f p = p) : Surjective f := by
  let : ConnectedSpace Side := isConnected_iff_connectedSpace.mp
    (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))
  have hclopen : IsClopen (range f) :=
    ⟨(isCompact_range f.continuous).isClosed, isOpen_range_threeSide_selfMap (E := E) f hinj hfix⟩
  exact range_eq_univ.mp (hclopen.eq_univ (range_nonempty f))

end EdwardsKirbyIndexThree
