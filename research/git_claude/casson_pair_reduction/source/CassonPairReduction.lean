import CassonPairReductionTarget

/-!
# LEAD-011 first leaf: proof of the frozen §9 relative pair reduction

Freedman (1982), proof of Theorem 1.1, pp. 412–413. From the compactified β-data
`CompactifiedBetaData T` on the actual candidate Casson handle we produce the full pair
homeomorphism `CandidatePairStandard T`.

Two steps.
1. `exists_interiorHomeomorph`: the countable-null relative sphere shrinking theorem
   (`CountableSphereShrinking.exists_homeomorph_fixing_closed_of_finite_largeFiberValues`)
   is applied to `f : S⁴ → S⁴` and the closed regular target set `C = f(S)`. Here
   `S = {nX} ∪ jX(W ∖ ∂⁻CH)` is the compactified protected collar. The resulting homeomorphism
   `e` fixes `nX ↦ nH`, so it restricts to a homeomorphism
   `Φ : CH ∖ ∂⁻CH ≃ₜ H ∖ ∂⁻H` that agrees with `β` on the collar.
2. `pairStandard_of_interiorHomeomorph`: glue `β` near the attaching region with `Φ` away from
   it. This is pure point-set topology.

This is the Core reduction only. The data `CompactifiedBetaData T` are not produced here. Their
producers are the actual design, Theorems 2.1, 5.1 and 8.1/8.3 (see `casson_lane_plan/PLAN.md`).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CassonPairReduction

open Set Topology Function
open Poincare4D.CoreCassonTarget
open Poincare4D.CassonPairReductionTargets

variable {T : Tree}

/-! ### The attaching regions are closed -/

/-- The literal standard attaching region `∂D² × int D²` is closed in `D² × int D²`. -/
theorem isClosed_HAttach (T : Tree) : IsClosed (HAttach T) := by
  have hA : HAttach T = (fun y : StandardOpenHandle T => y.1.1) ⁻¹'
      Metric.sphere 0 (FiniteKinkPorts.outerRadius (rootKinks T)) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact a.1.2
    · intro hy
      exact ⟨(⟨y.1.1, hy⟩, y.2), rfl⟩
  rw [hA]
  exact Metric.isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)

/-- The attaching region of the actual candidate Casson handle is `β⁻¹` of the standard one. -/
theorem CHAttach_eq_preimage (D : CompactifiedBetaData T) :
    CHAttach T = D.β ⁻¹' HAttach T := by
  ext x
  exact (D.pair x).symm

theorem isClosed_CHAttach (D : CompactifiedBetaData T) : IsClosed (CHAttach T) := by
  rw [CHAttach_eq_preimage D]
  exact (isClosed_HAttach T).preimage D.continuous_β

theorem attach_subset_collar (D : CompactifiedBetaData T) : CHAttach T ⊆ D.collar :=
  D.attach_subset_interior_collar.trans interior_subset

/-! ### The collar inverse of `β` -/

/-- `β | W` inverted on its image `β(W)`, a continuous map because `β | W` is an embedding. -/
theorem mem_range_collar (D : CompactifiedBetaData T) (y : D.β '' D.collar) :
    y.1 ∈ range (fun x : D.collar => D.β x) := by
  obtain ⟨x, hx, hxy⟩ := y.2
  exact ⟨⟨x, hx⟩, hxy⟩

def collarInv (D : CompactifiedBetaData T) (y : D.β '' D.collar) : CH T :=
  (D.isEmbedding_collar.toHomeomorph.symm ⟨y.1, mem_range_collar D y⟩).1

theorem continuous_collarInv (D : CompactifiedBetaData T) : Continuous (collarInv D) :=
  continuous_subtype_val.comp
    (D.isEmbedding_collar.toHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))

theorem collarInv_mem (D : CompactifiedBetaData T) (y : D.β '' D.collar) :
    collarInv D y ∈ D.collar :=
  (D.isEmbedding_collar.toHomeomorph.symm _).2

theorem β_collarInv (D : CompactifiedBetaData T) (y : D.β '' D.collar) :
    D.β (collarInv D y) = y.1 :=
  congrArg Subtype.val (D.isEmbedding_collar.toHomeomorph.apply_symm_apply
    ⟨y.1, mem_range_collar D y⟩)

theorem collarInv_β (D : CompactifiedBetaData T) {x : CH T} (hx : x ∈ D.collar) :
    collarInv D ⟨D.β x, mem_image_of_mem D.β hx⟩ = x :=
  congrArg Subtype.val (D.isEmbedding_collar.toHomeomorph_symm_apply ⟨x, hx⟩)

/-! ### Step 2: gluing `β` near the attaching region with an interior homeomorphism -/

section Glue

variable (D : CompactifiedBetaData T) (Φ : CHInterior T ≃ₜ HInterior T)

open scoped Classical in
/-- The glued map: `β` on the attaching region, `Φ` on its complement. -/
def glueFun (x : CH T) : StandardOpenHandle T :=
  if hx : x ∈ CHAttach T then D.β x else (Φ ⟨x, hx⟩).1

open scoped Classical in
/-- The glued inverse: the collar inverse of `β` on the attaching region, `Φ⁻¹` elsewhere. -/
def glueInv (y : StandardOpenHandle T) : CH T :=
  if hy : y ∈ HAttach T then
    collarInv D ⟨y, interior_subset (D.attach_subset_interior_image hy)⟩
  else (Φ.symm ⟨y, hy⟩).1

variable {D Φ}

theorem glueFun_of_not_mem {x : CH T} (hx : x ∉ CHAttach T) :
    glueFun D Φ x = (Φ ⟨x, hx⟩).1 :=
  dite_eq_right hx

theorem glueInv_of_not_mem {y : StandardOpenHandle T} (hy : y ∉ HAttach T) :
    glueInv D Φ y = (Φ.symm ⟨y, hy⟩).1 :=
  dite_eq_right hy

variable (hΦ : ∀ x : CHInterior T, x.1 ∈ D.collar → (Φ x).1 = D.β x.1)
include hΦ

theorem glueFun_of_mem_collar {x : CH T} (hx : x ∈ D.collar) : glueFun D Φ x = D.β x := by
  unfold glueFun
  split_ifs with hA
  · rfl
  · exact hΦ ⟨x, hA⟩ hx

theorem glueInv_of_mem_image {y : StandardOpenHandle T} (hy : y ∈ D.β '' D.collar) :
    glueInv D Φ y = collarInv D ⟨y, hy⟩ := by
  unfold glueInv
  split_ifs with hA
  · rfl
  · obtain ⟨x, hx, rfl⟩ := hy
    have hxA : x ∉ CHAttach T := fun h => hA ((D.pair x).2 h)
    have hΦx : Φ ⟨x, hxA⟩ = ⟨D.β x, hA⟩ := Subtype.ext (hΦ ⟨x, hxA⟩ hx)
    rw [collarInv_β D hx, ← hΦx, Homeomorph.symm_apply_apply]

theorem glueInv_glueFun (x : CH T) : glueInv D Φ (glueFun D Φ x) = x := by
  by_cases hA : x ∈ CHAttach T
  · have hx := attach_subset_collar D hA
    rw [glueFun_of_mem_collar hΦ hx, glueInv_of_mem_image hΦ (mem_image_of_mem D.β hx),
      collarInv_β D hx]
  · rw [glueFun_of_not_mem hA, glueInv_of_not_mem (Φ ⟨x, hA⟩).2]
    simp

theorem glueFun_glueInv (y : StandardOpenHandle T) : glueFun D Φ (glueInv D Φ y) = y := by
  by_cases hA : y ∈ HAttach T
  · have hy := interior_subset (D.attach_subset_interior_image hA)
    rw [glueInv_of_mem_image hΦ hy, glueFun_of_mem_collar hΦ (collarInv_mem D _),
      β_collarInv]
  · rw [glueInv_of_not_mem hA, glueFun_of_not_mem (Φ.symm ⟨y, hA⟩).2]
    simp

theorem continuous_glueFun : Continuous (glueFun D Φ) := by
  have hon : ContinuousOn (glueFun D Φ) (CHAttach T)ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (CHAttach T)ᶜ.domRestrict (glueFun D Φ) =
        fun x : ↥(CHAttach T)ᶜ => (Φ ⟨x.1, x.2⟩).1 :=
      funext fun x => glueFun_of_not_mem x.2
    rw [heq]
    exact continuous_subtype_val.comp (Φ.continuous.comp (continuous_subtype_val.subtype_mk _))
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ interior D.collar
  · refine D.continuous_β.continuousAt.congr ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
    exact (glueFun_of_mem_collar hΦ hz).symm
  · have hxA : x ∈ (CHAttach T)ᶜ := fun h => hx (D.attach_subset_interior_collar h)
    exact hon.continuousAt ((isClosed_CHAttach D).isOpen_compl.mem_nhds hxA)

theorem continuous_glueInv : Continuous (glueInv D Φ) := by
  have hon : ContinuousOn (glueInv D Φ) (HAttach T)ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (HAttach T)ᶜ.domRestrict (glueInv D Φ) =
        fun y : ↥(HAttach T)ᶜ => (Φ.symm ⟨y.1, y.2⟩).1 :=
      funext fun y => glueInv_of_not_mem y.2
    rw [heq]
    exact continuous_subtype_val.comp
      (Φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have honImage : ContinuousOn (glueInv D Φ) (D.β '' D.collar) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (D.β '' D.collar).domRestrict (glueInv D Φ) = collarInv D :=
      funext fun y => glueInv_of_mem_image hΦ y.2
    rw [heq]
    exact continuous_collarInv D
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ interior (D.β '' D.collar)
  · exact honImage.continuousAt (mem_interior_iff_mem_nhds.mp hy)
  · have hyA : y ∈ (HAttach T)ᶜ := fun h => hy (D.attach_subset_interior_image h)
    exact hon.continuousAt ((isClosed_HAttach T).isOpen_compl.mem_nhds hyA)

/-- The glued homeomorphism of the actual candidate Casson handle with the standard handle. -/
def glueHomeomorph : CH T ≃ₜ StandardOpenHandle T where
  toFun := glueFun D Φ
  invFun := glueInv D Φ
  left_inv := glueInv_glueFun hΦ
  right_inv := glueFun_glueInv hΦ
  continuous_toFun := continuous_glueFun hΦ
  continuous_invFun := continuous_glueInv hΦ

theorem glueHomeomorph_image_attach :
    glueHomeomorph hΦ '' CHAttach T = HAttach T := by
  ext y
  constructor
  · rintro ⟨x, hxA, rfl⟩
    change glueFun D Φ x ∈ HAttach T
    rw [glueFun_of_mem_collar hΦ (attach_subset_collar D hxA)]
    exact (D.pair x).2 hxA
  · intro hy
    obtain ⟨x, rfl⟩ := D.surjective_β y
    have hxA : x ∈ CHAttach T := (D.pair x).1 hy
    refine ⟨x, hxA, ?_⟩
    change glueFun D Φ x = D.β x
    exact glueFun_of_mem_collar hΦ (attach_subset_collar D hxA)

/-- Step 2: an interior homeomorphism agreeing with `β` on the collar gives the full pair. -/
theorem pairStandard_of_interiorHomeomorph : CandidatePairStandard T :=
  ⟨glueHomeomorph hΦ, glueHomeomorph_image_attach hΦ⟩

end Glue

/-! ### Step 1: the countable-null relative sphere shrinking on `f : S⁴ → S⁴` -/

section Shrink

variable (D : CompactifiedBetaData T)

theorem f_jX_eq (x : CHInterior T) (y : HInterior T) (h : D.β x.1 = y.1) :
    D.f (D.jX x).1 = (D.jH y).1 := by
  rw [D.f_jX x]
  have hy : (⟨D.β x.1, fun hb => x.2 ((D.pair x.1).1 hb)⟩ : HInterior T) = y :=
    Subtype.ext h
  rw [hy]

theorem f_jX_ne (x : CHInterior T) : D.f (D.jX x).1 ≠ D.nH := by
  rw [D.f_jX x]
  exact (D.jH _).2

theorem eq_nX_or_jX (p : DiagramSphere) : p = D.nX ∨ ∃ x : CHInterior T, (D.jX x).1 = p := by
  by_cases hp : p = D.nX
  · exact Or.inl hp
  · exact Or.inr ⟨D.jX.symm ⟨p, hp⟩, by rw [Homeomorph.apply_symm_apply]⟩

theorem surjective_f : Surjective D.f := by
  intro q
  by_cases hq : q = D.nH
  · exact ⟨D.nX, D.f_nX.trans hq.symm⟩
  · obtain ⟨y, hy⟩ := D.jH.surjective ⟨q, hq⟩
    obtain ⟨x, hx⟩ := D.surjective_β y.1
    have hxA : x ∉ CHAttach T := fun h => y.2 (by rw [← hx]; exact (D.pair x).2 h)
    refine ⟨(D.jX ⟨x, hxA⟩).1, ?_⟩
    rw [f_jX_eq D ⟨x, hxA⟩ y hx, hy]

/-- The part of the compactified domain lying off the compactified collar. -/
def offCollar : Set DiagramSphere :=
  Subtype.val '' (D.jX '' {x : CHInterior T | x.1 ∉ D.collar})

theorem isOpen_offCollar : IsOpen (offCollar D) := by
  have hU : IsOpen {x : CHInterior T | x.1 ∉ D.collar} :=
    D.isClosed_collar.isOpen_compl.preimage continuous_subtype_val
  exact (isOpen_ne (x := D.nX)).isOpenMap_subtype_val _ (D.jX.isOpenMap _ hU)

/-- The compactified protected collar `S = {nX} ∪ jX(W ∖ ∂⁻CH)`. -/
def compCollar : Set DiagramSphere := (offCollar D)ᶜ

theorem isClosed_compCollar : IsClosed (compCollar D) :=
  (isOpen_offCollar D).isClosed_compl

theorem nX_mem_compCollar : D.nX ∈ compCollar D := by
  rintro ⟨p, _, hp⟩
  exact p.2 hp

theorem jX_mem_compCollar {x : CHInterior T} (hx : x.1 ∈ D.collar) :
    (D.jX x).1 ∈ compCollar D := by
  rintro ⟨p, ⟨x', hx', rfl⟩, hp⟩
  have : x' = x := D.jX.injective (Subtype.ext hp)
  exact hx' (by rw [this]; exact hx)

theorem mem_collar_of_jX_mem {x : CHInterior T} (h : (D.jX x).1 ∈ compCollar D) :
    x.1 ∈ D.collar := by
  by_contra hx
  apply h
  exact ⟨D.jX x, ⟨x, hx, rfl⟩, rfl⟩

/-- Every point of the compactified collar is the only point of its fibre. -/
theorem fiber_compCollar {p : DiagramSphere} (hp : p ∈ compCollar D) (a : DiagramSphere)
    (ha : D.f a = D.f p) : a = p := by
  rcases eq_nX_or_jX D p with rfl | ⟨x, rfl⟩
  · rcases eq_nX_or_jX D a with rfl | ⟨x', rfl⟩
    · rfl
    · exact absurd (ha.trans D.f_nX) (f_jX_ne D x')
  · have hx := mem_collar_of_jX_mem D hp
    rcases eq_nX_or_jX D a with rfl | ⟨x', rfl⟩
    · exact absurd (ha.symm.trans D.f_nX) (f_jX_ne D x)
    · rw [D.f_jX x', D.f_jX x] at ha
      have hβ : D.β x'.1 = D.β x.1 := congrArg Subtype.val (D.jH.injective (Subtype.ext ha))
      have hx' : x'.1 ∈ D.collar := D.saturated_collar x'.1 x.1 hx hβ
      have hcol : (⟨x'.1, hx'⟩ : D.collar) = ⟨x.1, hx⟩ := D.isEmbedding_collar.injective hβ
      have : x' = x := Subtype.ext (congrArg (Subtype.val : D.collar → CH T) hcol)
      rw [this]

/-- The regular closed target set `C = f(S)`. -/
def regularTarget : Set DiagramSphere := D.f '' compCollar D

theorem isClosed_regularTarget : IsClosed (regularTarget D) :=
  ((isClosed_compCollar D).isCompact.image D.continuous_f).isClosed

theorem disjoint_regularTarget : Disjoint (regularTarget D) (SingularValues D.f) := by
  rw [disjoint_left]
  rintro q ⟨p, hp, rfl⟩ ⟨a, b, hab, ha, hb⟩
  exact hab ((fiber_compCollar D hp a ha).trans (fiber_compCollar D hp b hb).symm)

/-- Step 1: shrinking `f` rel the compactified collar gives an interior homeomorphism
`CH ∖ ∂⁻CH ≃ₜ H ∖ ∂⁻H` agreeing with `β` on the protected collar. -/
theorem exists_interiorHomeomorph :
    ∃ Φ : CHInterior T ≃ₜ HInterior T, ∀ x : CHInterior T, x.1 ∈ D.collar → (Φ x).1 = D.β x.1 := by
  obtain ⟨e, -, he⟩ :=
    CountableSphereShrinking.exists_homeomorph_fixing_closed_of_finite_largeFiberValues
      D.f D.continuous_f (surjective_f D) D.null D.nowhereDense
      (isClosed_regularTarget D) (disjoint_regularTarget D) one_pos
  have heX : e D.nX = D.nH := by
    rw [he D.nX (mem_image_of_mem D.f (nX_mem_compCollar D)), D.f_nX]
  have hiff : ∀ p : DiagramSphere, p ≠ D.nX ↔ e p ≠ D.nH := by
    intro p
    rw [← heX]
    exact e.injective.ne_iff.symm
  let e' : {p : DiagramSphere // p ≠ D.nX} ≃ₜ {q : DiagramSphere // q ≠ D.nH} := e.subtype hiff
  refine ⟨(D.jX.trans e').trans D.jH.symm, ?_⟩
  intro x hx
  have h1 : e' (D.jX x) = D.jH ⟨D.β x.1, fun hb => x.2 ((D.pair x.1).1 hb)⟩ := by
    apply Subtype.ext
    change e (D.jX x).1 = _
    rw [he (D.jX x).1 (mem_image_of_mem D.f (jX_mem_compCollar D hx)), D.f_jX x]
  have h2 : (D.jX.trans e').trans D.jH.symm x = D.jH.symm (e' (D.jX x)) := rfl
  rw [h2, h1, Homeomorph.symm_apply_apply]

end Shrink

/-- From compactified β-data on the actual candidate Casson handle, the full pair conclusion. -/
theorem candidatePairStandard_of_compactifiedBetaData (D : CompactifiedBetaData T) :
    CandidatePairStandard T := by
  obtain ⟨Φ, hΦ⟩ := exists_interiorHomeomorph D
  exact pairStandard_of_interiorHomeomorph hΦ

/-- LEAD-011 first leaf: the frozen raw target, proved. -/
theorem cassonPairReduction : cassonPairReductionTarget :=
  fun _ D => candidatePairStandard_of_compactifiedBetaData D

end Poincare4D.CassonPairReduction
