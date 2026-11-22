import H2KRawMotions
import H2KRawFaces
import H2KStripParam
import H2KBandMarks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def bevelLine (capLower : Bool) (r : ℝ) : C(unitInterval,ℝ × ℝ) :=
  ⟨fun t => (r*((t:ℝ)-(if capLower then 1 else 0)),0),
    (continuous_const.mul (continuous_subtype_val.sub continuous_const)).prodMk continuous_const⟩

theorem bevelLine_injective (capLower : Bool) {r : ℝ} (hr : 0 < r) : Injective (bevelLine capLower r) := by
  intro x y h
  have he := congrArg Prod.fst h
  change r*((x:ℝ)-(if capLower then 1 else 0)) = r*((y:ℝ)-(if capLower then 1 else 0)) at he
  exact Subtype.ext (by nlinarith only [he,hr])

theorem bevelLine_inBox (capLower : Bool) {a r : ℝ} (hr : 0 < r) (ha : r < a)
    (t : unitInterval) : bevelLine capLower r t ∈ depthBox a := by
  have h₀ := t.property.1
  have h₁ := t.property.2
  cases capLower
  · change (-a < r*((t:ℝ)-0) ∧ r*((t:ℝ)-0) < a) ∧ (-a < 0 ∧ 0 < a)
    exact ⟨⟨by nlinarith,by nlinarith⟩,by constructor <;> linarith⟩
  · change (-a < r*((t:ℝ)-1) ∧ r*((t:ℝ)-1) < a) ∧ (-a < 0 ∧ 0 < a)
    exact ⟨⟨by nlinarith,by nlinarith⟩,by constructor <;> linarith⟩

theorem bevelLine_sign (capLower : Bool) {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    if capLower then (bevelLine capLower r t).1 ≤ 0 else 0 ≤ (bevelLine capLower r t).1 := by
  cases capLower
  · change 0 ≤ r*((t:ℝ)-0)
    positivity [t.property.1]
  · change r*((t:ℝ)-1) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.2 t.property.2)

theorem bevelLine_cut_endpoint (capLower : Bool) {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    (bevelLine capLower r t).1 = 0 ↔ t = (if capLower then 1 else 0) := by
  change r*((t:ℝ)-(if capLower then 1 else 0)) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right hr.ne',sub_eq_zero]
  cases capLower
  · change (t:ℝ) = ((0:unitInterval):ℝ) ↔ t = 0
    exact Subtype.ext_iff.symm
  · change (t:ℝ) = ((1:unitInterval):ℝ) ↔ t = 1
    exact Subtype.ext_iff.symm

theorem bevelLine_cap_endpoint (capLower : Bool) {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    ¬ |(bevelLine capLower r t).1| < r ↔ t = (if capLower then 0 else 1) := by
  have hs := bevelLine_sign capLower hr t
  have h₀ := t.property.1
  have h₁ := t.property.2
  cases capLower
  · change 0 ≤ r*((t:ℝ)-0) at hs
    change ¬ |r*((t:ℝ)-0)| < r ↔ t = 1
    rw [abs_of_nonneg hs,not_lt]
    constructor
    · intro h
      have ht : (1:ℝ) ≤ (t:ℝ) := le_of_mul_le_mul_left (by linarith) hr
      exact Subtype.ext (h₁.antisymm ht)
    · intro h
      simp [h]
  · change r*((t:ℝ)-1) ≤ 0 at hs
    change ¬ |r*((t:ℝ)-1)| < r ↔ t = 0
    rw [abs_of_nonpos hs,not_lt]
    constructor
    · intro h
      have ht : (t:ℝ) ≤ 0 := le_of_mul_le_mul_left (by linarith) hr
      exact Subtype.ext (ht.antisymm h₀)
    · intro h
      simp [h]

/-- The compact bevel side with its intended endpoints before the common
motion. Its cap endpoint is precisely the point left by the open crop. -/
structure RawSideBand (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    (capLower : Bool) (S : Set (W U)) where
  mark : RelTriad U
  crop : Set (W U)
  crop_open : IsOpen crop
  side_eq : mark.side = mark.carrier
  carrier_in : mark.carrier ⊆ capAt O i j.1 S
  carrier_zone : mark.carrier ⊆ germRegion O i j
  cut_end : ∀ x ∈ mark.carrier, x ∈ rawCut O i j.2 ↔ x ∈ (if capLower then mark.upper else mark.lower)
  cap_end : ∀ x ∈ mark.carrier, x ∉ crop ↔ x ∈ (if capLower then mark.lower else mark.upper)

def emptySideBand (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    (b : Bool) (S : Set (W U)) : RawSideBand O i j b S where
  mark := emptyMarking
  crop := ∅
  crop_open := isOpen_empty
  side_eq := rfl
  carrier_in := empty_subset _
  carrier_zone := empty_subset _
  cut_end := fun _ hx => hx.elim
  cap_end := fun _ hx => hx.elim

variable {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C S : Set (W U)}
    (B : ActualRidgeBox O i j C) (hC : C ⊆ germRegion O i j) (capLower : Bool)

private theorem radius_lt_scale : B.radius < B.scale := by
  linarith [B.radius_pos,B.radius_small]

/-- Product band on the physical cap. One Bool governs both the sign of
the cut and the horizontal role carried by that cap. -/
def sideBandOfBox
    (hS : ∀ x ∈ C, ridgeDepth O i j.1 x = 0 →
      (if capLower then B.depths.cut x ≤ 0 else 0 ≤ B.depths.cut x) → x ∈ S) :
    RawSideBand O i j capLower S := by
  let K := ridgeAt O i j
  let : CompactSpace K := isCompact_iff_compactSpace.mp (ridgeAt_compact O i j)
  let l := bevelLine capLower B.radius
  have hl : ∀ t, l t ∈ depthBox B.scale :=
    bevelLine_inBox capLower B.radius_pos (radius_lt_scale B)
  let e := stripParam B.localBox l hl
  have hi : Injective e := stripParam_injective B.localBox l hl
    (bevelLine_injective capLower B.radius_pos)
  let M := productMarking e hi
  let crop := B.localBox.region ∩ B.depths.cut ⁻¹' Ioo (-B.radius) B.radius
  have hcrop : IsOpen crop :=
    B.localBox.region_open.inter (isOpen_Ioo.preimage B.depths.smooth.continuous)
  have data (q : K × unitInterval) :
      e q ∈ B.localBox.region ∧
      (B.depths.cut (e q),ridgeDepth O i j.1 (e q)) = l q.2 :=
    ⟨stripParam_region B.localBox l hl q,stripParam_read B.localBox l hl q⟩
  refine ⟨M,crop,hcrop,rfl,?_,?_,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    have hh := data q
    have hz : ridgeDepth O i j.1 (e q) = 0 := congrArg Prod.snd hh.2
    have hf : B.depths.cut (e q) = (l q.2).1 := congrArg Prod.fst hh.2
    have hs := bevelLine_sign capLower B.radius_pos q.2
    change (if capLower then (l q.2).1 ≤ 0 else 0 ≤ (l q.2).1) at hs
    exact ⟨hS _ (B.source_within hh.1) hz (hf.symm ▸ hs),hz⟩
  · rintro _ ⟨q,rfl⟩
    exact hC (B.source_within (data q).1)
  · rintro _ ⟨q,rfl⟩
    have hh := data q
    have hz : ridgeDepth O i j.1 (e q) = 0 := congrArg Prod.snd hh.2
    have hf : B.depths.cut (e q) = (l q.2).1 := congrArg Prod.fst hh.2
    rw [rawCut_read B.depths hC (B.source_within hh.1) hz,hf]
    have hr := bevelLine_cut_endpoint capLower B.radius_pos q.2
    change (l q.2).1 = 0 ↔ _ at hr
    cases capLower
    · exact hr.trans (bandEnd_iff e hi q 0).symm
    · exact hr.trans (bandEnd_iff e hi q 1).symm
  · rintro _ ⟨q,rfl⟩
    have hh := data q
    have hf : B.depths.cut (e q) = (l q.2).1 := congrArg Prod.fst hh.2
    have hEq : (e q ∉ crop) ↔ ¬ |(l q.2).1| < B.radius := by
      change ¬ (e q ∈ B.localBox.region ∧ B.depths.cut (e q) ∈ Ioo (-B.radius) B.radius) ↔ _
      rw [hf,abs_lt]
      simp [hh.1]
    rw [hEq]
    have hr := bevelLine_cap_endpoint capLower B.radius_pos q.2
    change ¬ |(l q.2).1| < B.radius ↔ _ at hr
    cases capLower
    · exact hr.trans (bandEnd_iff e hi q 1).symm
    · exact hr.trans (bandEnd_iff e hi q 0).symm

end Poincare4D.H2K
