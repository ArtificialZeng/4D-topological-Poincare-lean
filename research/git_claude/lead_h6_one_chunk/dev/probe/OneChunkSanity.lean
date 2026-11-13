import OneChunkTarget

/-!
LEAD-CL-H6-CHUNK. Sanity instance and one refuted variant. Original theorem INCOMPLETE.

The honest product chunk: for a compact `P`, the whole cylinder `W ⊤ = P × [0,1]` is a
certified topological chunk with zero handles, the empty exchange and the identity
product. This inhabits the intrinsic interface only. `ExchangedChunk I i` is NOT
instantiated: that needs an `OriginalRealization` and all of H1-H5.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10H6.Sanity
open Section10Skeleton ProperCobordism
open CompactTriadInterface (Handle Foot FreeFace sphereDisk zeroDisk)

variable (P : Type) [TopologicalSpace P]

/-- Point of the full cylinder `W ⊤ = P × [0,1]`. -/
def pt (p : P) (t : unitInterval) : W (⊤ : Opens P) := ⟨(p,t), Or.inr trivial⟩

theorem continuous_pt : Continuous (fun q : P × unitInterval => pt P q.1 q.2) :=
  Continuous.subtype_mk continuous_id _

theorem pt_eta (w : W (⊤ : Opens P)) : pt P w.val.1 w.val.2 = w := Subtype.ext rfl

def lowerSet : Set (W (⊤ : Opens P)) := {w | w.val.2 = 0}
def upperSet : Set (W (⊤ : Opens P)) := {w | w.val.2 = 1}

theorem isClosed_lowerSet : IsClosed (lowerSet P) :=
  isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
theorem isClosed_upperSet : IsClosed (upperSet P) :=
  isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

/-- Continuous map out of an empty space. -/
def emptyMap (A B : Type) [TopologicalSpace A] [TopologicalSpace B] [IsEmpty A] : C(A,B) :=
  ⟨fun a => isEmptyElim a, continuous_iff_continuousAt.mpr fun a => isEmptyElim a⟩

def emptyHomeo (A B : Type) [TopologicalSpace A] [TopologicalSpace B] [IsEmpty A] [IsEmpty B] :
    A ≃ₜ B where
  toEquiv := Equiv.equivOfIsEmpty A B
  continuous_toFun := continuous_iff_continuousAt.mpr fun a => isEmptyElim a
  continuous_invFun := continuous_iff_continuousAt.mpr fun a => isEmptyElim a

variable [CompactSpace P]

instance : CompactSpace (W (⊤ : Opens P)) := by
  refine ⟨?_⟩
  have h := isCompact_range (continuous_pt P)
  have hr : range (fun q : P × unitInterval => pt P q.1 q.2) = univ :=
    eq_univ_of_forall fun w => ⟨w.val, pt_eta P w⟩
  rwa [hr] at h

/-- The honest product chunk: the whole cylinder over a compact `P`, with empty side. -/
def triad : RelTriad (⊤ : Opens P) where
  carrier := univ
  lower := lowerSet P
  upper := upperSet P
  side := ∅
  edge := ∅
  boundary := lowerSet P ∪ ∅ ∪ upperSet P
  compact := isCompact_univ
  lower_compact := (isClosed_lowerSet P).isCompact
  upper_compact := (isClosed_upperSet P).isCompact
  side_compact := isCompact_empty
  lower_in := subset_univ _
  upper_in := subset_univ _
  side_in := subset_univ _
  boundary_eq := rfl
  edge_eq := (empty_inter _).symm
  side_chart := emptyHomeo _ _
  side_lower := fun x => x.property.elim
  side_upper := fun x => x.property.elim

/-- Its product coordinates: literally the identity of `P × [0,1]`. -/
def product : TriadProduct (triad P) where
  e :=
    { toFun := fun x => (⟨pt P x.val.val.1 0, rfl⟩, x.val.val.2)
      invFun := fun q => ⟨pt P q.1.val.val.1 q.2, trivial⟩
      left_inv := fun x => Subtype.ext (pt_eta P x.val)
      right_inv := fun q => Prod.ext
        (Subtype.ext (Subtype.ext (Prod.ext rfl q.1.property.symm))) rfl
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
        · exact (continuous_pt P).comp
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
              continuous_const)
        · exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_pt P).comp
          ((continuous_fst.comp (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd) }
  lower := fun x => Prod.ext
    (Subtype.ext (Subtype.ext (Prod.ext rfl x.property.symm))) x.property
  upper := fun _ => Iff.rfl
  side := fun x => x.property.elim


variable [T2Space P] [ChartedSpace Euclidean4 P]

def wholeHomeo : (triad P).carrier ≃ₜ P × unitInterval where
  toFun := fun x => x.val.val
  invFun := fun q => ⟨pt P q.1 q.2, trivial⟩
  left_inv := fun x => Subtype.ext (pt_eta P x.val)
  right_inv := fun _ => rfl
  continuous_toFun := continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pt P) _

def lowerHomeo : (triad P).lower ≃ₜ P where
  toFun := fun y => y.val.val.1
  invFun := fun p => ⟨pt P p 0, rfl⟩
  left_inv := fun y => Subtype.ext (Subtype.ext (Prod.ext rfl y.property.symm))
  right_inv := fun _ => rfl
  continuous_toFun := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk
    ((continuous_pt P).comp (continuous_id.prodMk continuous_const)) _

def upperHomeo : (triad P).upper ≃ₜ P where
  toFun := fun y => y.val.val.1
  invFun := fun p => ⟨pt P p 1, rfl⟩
  left_inv := fun y => Subtype.ext (Subtype.ext (Prod.ext rfl y.property.symm))
  right_inv := fun _ => rfl
  continuous_toFun := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk
    ((continuous_pt P).comp (continuous_id.prodMk continuous_const)) _

def halfTime (t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
def upTime (t : unitInterval) : unitInterval :=
  ⟨1 - (t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

theorem continuous_halfTime : Continuous halfTime :=
  Continuous.subtype_mk (continuous_subtype_val.div_const 2) _
theorem continuous_upTime : Continuous upTime :=
  Continuous.subtype_mk (continuous_const.sub (continuous_subtype_val.div_const 2)) _

instance : CompactSpace (lowerSet P) := isCompact_iff_compactSpace.mp (isClosed_lowerSet P).isCompact
instance : CompactSpace (upperSet P) := isCompact_iff_compactSpace.mp (isClosed_upperSet P).isCompact

/-- Collar of an end face moving along the interval by the time map `τ`. -/
def endCollarMap (F : Set (W (⊤ : Opens P))) (τ : unitInterval → unitInterval)
    (hτ : Continuous τ) : C(F × unitInterval, (triad P).carrier) :=
  ⟨fun q => ⟨pt P q.1.val.val.1 (τ q.2), trivial⟩, Continuous.subtype_mk
    ((continuous_pt P).comp ((continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk (hτ.comp continuous_snd))) _⟩

theorem endCollarMap_injective (F : Set (W (⊤ : Opens P))) (c : unitInterval)
    (hF : ∀ w ∈ F, w.val.2 = c) (τ : unitInterval → unitInterval) (hτ : Continuous τ)
    (hinj : Injective τ) : Injective (endCollarMap P F τ hτ) := by
  intro q q' h
  have h' : (q.1.val.val.1, τ q.2) = (q'.1.val.val.1, τ q'.2) :=
    congrArg (fun x : (triad P).carrier => x.val.val) h
  have h1 := (Prod.mk.inj h').1
  have h2 := hinj (Prod.mk.inj h').2
  exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext h1
    ((hF _ q.1.property).trans (hF _ q'.1.property).symm)))) h2

theorem halfTime_injective : Injective halfTime := by
  intro s t h
  have := congrArg Subtype.val h
  simp only [halfTime] at this
  exact Subtype.ext (by linarith)
theorem upTime_injective : Injective upTime := by
  intro s t h
  have := congrArg Subtype.val h
  simp only [upTime] at this
  exact Subtype.ext (by linarith)

def lowerCollar : FaceCollar (triad P) (lowerSet P) where
  map := endCollarMap P (lowerSet P) halfTime continuous_halfTime
  embedding := ((endCollarMap P (lowerSet P) halfTime continuous_halfTime).continuous.isClosedEmbedding
    (endCollarMap_injective P _ 0 (fun _ h => h) _ _ halfTime_injective)).isEmbedding
  zero := fun x => Subtype.ext (Prod.ext rfl
    ((show halfTime 0 = 0 from Subtype.ext (by simp [halfTime])).trans x.property.symm))
  face_iff := by
    intro q
    constructor
    · intro h
      have h' : halfTime q.2 = 0 := h
      have := congrArg Subtype.val h'
      simp only [halfTime, Set.Icc.coe_zero] at this
      exact Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)
    · intro h
      show halfTime q.2 = 0
      rw [h]; exact Subtype.ext (by simp [halfTime])
  open_image := by
    have he : (endCollarMap P (lowerSet P) halfTime continuous_halfTime) '' {q | (q.2 : ℝ) < 1} =
        {x : (triad P).carrier | (x.val.val.2 : ℝ) < 1 / 2} := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        have hq' : (q.2 : ℝ) < 1 := hq
        show (q.2 : ℝ) / 2 < 1 / 2
        linarith
      · intro hx
        have hx' : (x.val.val.2 : ℝ) < 1 / 2 := hx
        have h0 := x.val.val.2.property.1
        refine ⟨(⟨pt P x.val.val.1 0, rfl⟩, ⟨2 * (x.val.val.2 : ℝ), by constructor <;> linarith⟩),
          ?_, ?_⟩
        · show 2 * (x.val.val.2 : ℝ) < 1
          linarith
        · exact Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext
            (show 2 * (x.val.val.2 : ℝ) / 2 = (x.val.val.2 : ℝ) by ring))))
    rw [he]
    exact isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val))) continuous_const

def upperCollar : FaceCollar (triad P) (upperSet P) where
  map := endCollarMap P (upperSet P) upTime continuous_upTime
  embedding := ((endCollarMap P (upperSet P) upTime continuous_upTime).continuous.isClosedEmbedding
    (endCollarMap_injective P _ 1 (fun _ h => h) _ _ upTime_injective)).isEmbedding
  zero := fun x => Subtype.ext (Prod.ext rfl
    ((show upTime 0 = 1 from Subtype.ext (by simp [upTime])).trans x.property.symm))
  face_iff := by
    intro q
    constructor
    · intro h
      have h' : upTime q.2 = 1 := h
      have := congrArg Subtype.val h'
      simp only [upTime, Set.Icc.coe_one] at this
      exact Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)
    · intro h
      show upTime q.2 = 1
      rw [h]; exact Subtype.ext (by simp [upTime])
  open_image := by
    have he : (endCollarMap P (upperSet P) upTime continuous_upTime) '' {q | (q.2 : ℝ) < 1} =
        {x : (triad P).carrier | 1 / 2 < (x.val.val.2 : ℝ)} := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        have hq' : (q.2 : ℝ) < 1 := hq
        show 1 / 2 < 1 - (q.2 : ℝ) / 2
        linarith
      · intro hx
        have hx' : 1 / 2 < (x.val.val.2 : ℝ) := hx
        have h1 := x.val.val.2.property.2
        refine ⟨(⟨pt P x.val.val.1 1, rfl⟩, ⟨2 - 2 * (x.val.val.2 : ℝ), by constructor <;> linarith⟩),
          ?_, ?_⟩
        · show 2 - 2 * (x.val.val.2 : ℝ) < 1
          linarith
        · exact Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext
            (show 1 - (2 - 2 * (x.val.val.2 : ℝ)) / 2 = (x.val.val.2 : ℝ) by ring))))
    rw [he]
    exact isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val)))

def sideCollar : FaceCollar (triad P) (∅ : Set (W (⊤ : Opens P))) where
  map := emptyMap _ _
  embedding := Topology.IsEmbedding.of_subsingleton _
  zero := fun x => x.property.elim
  face_iff := fun q => q.1.property.elim
  open_image := by
    rw [Set.eq_empty_of_isEmpty {q : (∅ : Set (W (⊤ : Opens P))) × unitInterval | (q.2 : ℝ) < 1},
      image_empty]
    exact isOpen_empty

/-- Intrinsic topological certificate of the honest product chunk. -/
def certificate : TopCertificate (triad P) where
  closed_embedding := isClosed_univ.isClosedEmbedding_subtypeVal
  ends_disjoint := by
    rw [Set.disjoint_left]
    intro w h0 h1
    have h0' : w.val.2 = 0 := h0
    have h1' : w.val.2 = 1 := h1
    rw [h0'] at h1'
    exact zero_ne_one h1'
  manifold := by
    intro x
    by_cases h : (x.val.val.2 : ℝ) < 1
    · refine ⟨(wholeHomeo P).toOpenPartialHomeomorph.trans
        ((chartAt Euclidean4 x.val.val.1).prod (IccLeftChart 0 1)),
        ⟨trivial, mem_chart_source _ _, h⟩, ?_⟩
      intro y hy
      have hlt : (y.val.val.2 : ℝ) < 1 := hy.2.2
      have hc : ((((wholeHomeo P).toOpenPartialHomeomorph.trans
          ((chartAt Euclidean4 x.val.val.1).prod (IccLeftChart 0 1))) y).2.val 0) =
          (y.val.val.2 : ℝ) - 0 := rfl
      rw [hc]
      constructor
      · intro h0
        exact Or.inl (Or.inl (Subtype.ext (by simpa using h0)))
      · rintro ((hl | he) | hu)
        · have hl' : y.val.val.2 = 0 := hl
          rw [hl']; simp
        · exact he.elim
        · have hu' : y.val.val.2 = 1 := hu
          rw [hu'] at hlt
          exact absurd hlt (by simp)
    · have h1 : (0 : ℝ) < x.val.val.2 := by
        have := x.val.val.2.property.2
        have h' : (1 : ℝ) ≤ x.val.val.2 := not_lt.mp h
        linarith
      refine ⟨(wholeHomeo P).toOpenPartialHomeomorph.trans
        ((chartAt Euclidean4 x.val.val.1).prod (IccRightChart 0 1)),
        ⟨trivial, mem_chart_source _ _, h1⟩, ?_⟩
      intro y hy
      have hlt : (0 : ℝ) < (y.val.val.2 : ℝ) := hy.2.2
      have hc : ((((wholeHomeo P).toOpenPartialHomeomorph.trans
          ((chartAt Euclidean4 x.val.val.1).prod (IccRightChart 0 1))) y).2.val 0) =
          1 - (y.val.val.2 : ℝ) := rfl
      rw [hc]
      constructor
      · intro h0
        exact Or.inr (Subtype.ext (by simp only [Set.Icc.coe_one]; linarith))
      · rintro ((hl | he) | hu)
        · have hl' : y.val.val.2 = 0 := hl
          rw [hl'] at hlt
          exact absurd hlt (by simp)
        · exact he.elim
        · have hu' : y.val.val.2 = 1 := hu
          rw [hu']; simp
  lower_manifold := fun x _ =>
    ⟨(lowerHomeo P).toOpenPartialHomeomorph.trans (chartAt Euclidean4 x.val.val.1),
      ⟨trivial, mem_chart_source _ _⟩, fun _ _ h => h⟩
  upper_manifold := fun x _ =>
    ⟨(upperHomeo P).toOpenPartialHomeomorph.trans (chartAt Euclidean4 x.val.val.1),
      ⟨trivial, mem_chart_source _ _⟩, fun _ _ h => h⟩
  edge_manifold := fun x => x.property.elim
  lowerCollar := lowerCollar P
  upperCollar := upperCollar P
  sideCollar := sideCollar P
  lower_collar_side := fun _ => Iff.rfl
  upper_collar_side := fun _ => Iff.rfl
  side_collar_lower := fun q => q.1.property.elim
  side_collar_upper := fun q => q.1.property.elim


instance : CompactSpace ((triad P).lower) := inferInstanceAs (CompactSpace (lowerSet P))

/-- Zero handles: the collar of the lower face is the whole chunk. -/
def presentation : CancellingPresentation (triad P) where
  baseMap := ⟨fun q => pt P q.1.val.val.1 q.2, (continuous_pt P).comp
    ((continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)⟩
  base_embedding := by
    refine (Continuous.isClosedEmbedding (ContinuousMap.continuous _) ?_).isEmbedding
    intro q q' h
    have h' : (q.1.val.val.1, q.2) = (q'.1.val.val.1, q'.2) :=
      congrArg (fun x : W (⊤ : Opens P) => x.val) h
    exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext (Prod.mk.inj h').1
      (q.1.property.trans q'.1.property.symm)))) (Prod.mk.inj h').2
  base_lower := fun x => Subtype.ext (Prod.ext rfl x.property.symm)
  base_side := fun x => x.property.elim
  base_side_iff := fun _ => Iff.rfl
  two := 0
  three := 0
  matching := Equiv.refl _
  cell2 := emptyMap _ _
  cell3 := emptyMap _ _
  cell2_embedding := Topology.IsEmbedding.of_subsingleton _
  cell3_embedding := Topology.IsEmbedding.of_subsingleton _
  carrier_eq := by
    refine (eq_univ_of_forall fun w => ?_).symm
    exact Or.inl (Or.inl ⟨(⟨pt P w.val.1 0, rfl⟩, w.val.2), pt_eta P w⟩)
  cell2_base := fun q => q.1.elim0
  foot2 := fun q => q.1.elim0
  cell3_base := fun q => q.1.elim0
  foot3 := fun q => q.1.elim0
  across := fun k => k.elim0
  along := fun k => k.elim0
  across_embedding := fun k => k.elim0
  along_embedding := fun k => k.elim0
  acrossCo := fun k => k.elim0
  alongCo := fun k => k.elim0
  acrossCo_embedding := fun k => k.elim0
  alongCo_embedding := fun k => k.elim0
  across_cover := fun k => k.elim0
  along_cover := fun k => k.elim0
  across_seam := fun k => k.elim0
  along_seam := fun k => k.elim0
  across_glue := fun k => k.elim0
  along_glue := fun k => k.elim0
  crossing := fun k => k.elim0
  crossing_only := fun k => k.elim0
  upper_eq := by
    ext w
    constructor
    · intro hw
      refine Or.inl (Or.inl ⟨⟨(⟨pt P w.val.1 0, rfl⟩, 1), rfl, ?_⟩, ?_⟩)
      · exact Subtype.ext (Prod.ext rfl (show (1 : unitInterval) = w.val.2 from hw.symm))
      · rintro (⟨q,-,-⟩ | ⟨q,-,-⟩) <;> exact q.1.elim0
    · rintro ((⟨⟨b,hb,rfl⟩,-⟩ | ⟨⟨q,-,-⟩,-⟩) | ⟨q,-,-⟩)
      · exact hb
      · exact q.1.elim0
      · exact q.1.elim0

/-- Empty action: nothing removed, nothing added, the carrier is unchanged. -/
theorem exchange_empty : (triad P).carrier = exchangedCarrier (univ : Set (W (⊤ : Opens P))) ∅ ∅ := by
  simp [exchangedCarrier, triad]

/-- The honest instance satisfies the conclusion of `cancellationProductTarget`. -/
theorem product_nonempty : Nonempty (TriadProduct (triad P)) := ⟨product P⟩

/-- A DELIBERATELY FALSE variant: "the exchanged chunk keeps the carrier of the chunk
before the move" (the only way to inherit that chunk's smooth inclusion verbatim). -/
def inheritedCarrierVariant : Prop :=
  ∀ {P : Type} [TopologicalSpace P] {U : Opens P} (Z : RelTriad U) (pre removed added : Set (W U)),
    TopCertificate Z → CancellingPresentation Z →
    Z.carrier = exchangedCarrier pre removed added → Z.carrier = pre

/-- Half slabs of the cylinder: the chunk before an exchange and the piece added to it. -/
def lowerHalf : Set (W (⊤ : Opens P)) := {w | (w.val.2 : ℝ) ≤ 1 / 2}
def upperHalf : Set (W (⊤ : Opens P)) := {w | 1 / 2 ≤ (w.val.2 : ℝ)}

theorem exchange_halves :
    (triad P).carrier = exchangedCarrier (lowerHalf P) ∅ (upperHalf P) := by
  refine (eq_univ_of_forall fun w => ?_).symm
  rcases le_total (w.val.2 : ℝ) (1 / 2) with h | h
  · exact Or.inl (subset_closure ⟨h, fun h' => h'⟩)
  · exact Or.inr h

end Poincare4D.Section10H6.Sanity

namespace Poincare4D.Section10H6.Sanity
open Section10Skeleton

/-- COMPILED REFUTATION on the four-sphere: the certified product chunk over `Sphere4`
is the exchange of its lower half with the upper half added, and is not the lower half. -/
theorem inheritedCarrierVariant_false : ¬ inheritedCarrierVariant := by
  intro h
  have hp : (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) ∈ Sphere4 := by
    simp [Sphere4]
  have he := h (triad Sphere4) (lowerHalf Sphere4) ∅ (upperHalf Sphere4)
    (certificate Sphere4) (presentation Sphere4) (exchange_halves Sphere4)
  have hm : pt Sphere4 ⟨_,hp⟩ 1 ∈ (triad Sphere4).carrier := trivial
  rw [he] at hm
  have hm' : ((1 : unitInterval) : ℝ) ≤ 1 / 2 := hm
  norm_num at hm'

/-- Non-vacuity on an actual manifold: the interface is inhabited over `Sphere4`. -/
theorem sphere_instance :
    ∃ Z : RelTriad (⊤ : TopologicalSpace.Opens Sphere4),
      Nonempty (TopCertificate Z) ∧ Nonempty (CancellingPresentation Z) ∧
        Nonempty (TriadProduct Z) ∧ Z.carrier = exchangedCarrier Set.univ ∅ ∅ :=
  ⟨triad Sphere4, ⟨certificate Sphere4⟩, ⟨presentation Sphere4⟩, ⟨product Sphere4⟩,
    exchange_empty Sphere4⟩

end Poincare4D.Section10H6.Sanity
