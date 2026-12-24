import Submission.P4D.Port436
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

noncomputable section

/-! An actual uniformly covered strip in a compact cylinder image.
The open image of the source interior is an explicit geometric premise;
no range-containment or inverse certificate is assumed. In the intended
application that open image must be supplied by invariance of domain. -/

noncomputable section
set_option autoImplicit false

namespace CylinderImageStrip
open Set Topology

abbrev Segment := Icc (-4 : ℝ) 5

def sourceInterior (X : Type*) : Set (Segment × X) :=
  {p | -4 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 5}

def strip (X : Type*) (δ : ℝ) : Set (ℝ × X) :=
  Ioo (-4 + δ) (5 - δ) ×ˢ univ

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]

/-- The whole central strip is forced into the actual cylinder image.
Fibre injectivity is not needed once the actual interior image is open. -/
theorem strip_subset_range (h : C(Segment × X, ℝ × X))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hopen : IsOpen (h '' sourceInterior X))
    (hclose : ∀ p, |(h p).1 - (p.1 : ℝ)| ≤ δ) :
    strip X δ ⊆ range h := by
  let S := strip X δ
  let A : Set S := Subtype.val ⁻¹' range h
  have hclosed : IsClosed (range h) := (isCompact_range h.continuous).isClosed
  have hAclosed : IsClosed A := hclosed.preimage continuous_subtype_val
  have hpre : A = Subtype.val ⁻¹' (h '' sourceInterior X) := by
    ext z
    constructor
    · rintro ⟨p, hp⟩
      have hzlo : -4 + δ < (h p).1 := by
        have hz := z.property.1.1
        change -4 + δ < z.val.1 at hz
        rwa [← hp] at hz
      have hzhi : (h p).1 < 5 - δ := by
        have hz := z.property.1.2
        change z.val.1 < 5 - δ at hz
        rwa [← hp] at hz
      have hc := abs_le.mp (hclose p)
      have htlo : -4 < (p.1 : ℝ) := by linarith [p.1.property.1]
      have hthi : (p.1 : ℝ) < 5 := by linarith [p.1.property.2]
      exact ⟨p, ⟨htlo, hthi⟩, hp⟩
    · rintro ⟨p, _, hp⟩
      exact ⟨p, hp⟩
  have hAopen : IsOpen A := by
    rw [hpre]
    exact hopen.preimage continuous_subtype_val
  have hSconnected : IsPreconnected S :=
    isPreconnected_Ioo.prod isPreconnected_univ
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hSconnected
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let p₀ : Segment × X := (⟨0, by norm_num⟩, x₀)
  have hzero := abs_le.mp (hclose p₀)
  have hz : h p₀ ∈ S := by
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> dsimp [p₀] at hzero ⊢ <;> linarith
  have hAnonempty : A.Nonempty := ⟨⟨h p₀, hz⟩, p₀, rfl⟩
  have hAuniv : A = univ := (show IsClopen A from ⟨hAclosed, hAopen⟩).eq_univ hAnonempty
  intro y hy
  change (⟨y, hy⟩ : S) ∈ A
  rw [hAuniv]
  exact mem_univ _

/-- The same bound for every parameter covers the whole parameter-times-strip
inside the literal total family image. No compactness or separation of P is used. -/
theorem parameter_strip_subset_total_image {P : Type*} [TopologicalSpace P]
    (f : C(P × (Segment × X), ℝ × X)) {δ : ℝ}
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hopen : ∀ p, IsOpen ((fun q => f (p, q)) '' sourceInterior X))
    (hclose : ∀ p q, |(f (p, q)).1 - (q.1 : ℝ)| ≤ δ) :
    (univ : Set P) ×ˢ strip X δ ⊆
      range (fun z : P × (Segment × X) => (z.1, f z)) := by
  rintro ⟨p, y⟩ ⟨_, hy⟩
  let h : C(Segment × X, ℝ × X) :=
    ⟨fun q => f (p, q), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨q, hq⟩ := strip_subset_range h hδ hδsmall (hopen p) (hclose p) hy
  exact ⟨(p, q), Prod.ext rfl hq⟩

/-- The actual inclusion supplies the hypotheses and is a nonvacuous
application of the strip producer, for every compact connected X. -/
theorem strip_subset_range_inclusion {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12) :
    strip X δ ⊆ range (fun p : Segment × X => ((p.1 : ℝ), p.2)) := by
  let h : C(Segment × X, ℝ × X) :=
    ⟨fun p => ((p.1 : ℝ), p.2),
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
  have hi : h '' sourceInterior X = Ioo (-4 : ℝ) 5 ×ˢ (univ : Set X) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, mem_univ _⟩
    · rintro ⟨hy, _⟩
      exact ⟨(⟨y.1, le_of_lt hy.1, le_of_lt hy.2⟩, y.2), hy, rfl⟩
  apply strip_subset_range h hδ hδsmall
  · rw [hi]
    exact isOpen_Ioo.prod isOpen_univ
  · intro p
    dsimp [h]
    simpa using le_of_lt hδ

end CylinderImageStrip
