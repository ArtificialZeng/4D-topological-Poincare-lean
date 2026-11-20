import H2FStatementsR2

noncomputable section

set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace Poincare4D.A2X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5

abbrev WidthTwo := Set.Icc (0 : ℝ) 2

def bottomHeight (a : WidthTwo) : unitInterval :=
  ⟨(a : ℝ) / 8, ⟨by linarith [a.property.1], by linarith [a.property.2]⟩⟩

def topHeight (a : WidthTwo) : unitInterval :=
  ⟨1 - (a : ℝ) / 8, ⟨by linarith [a.property.2], by linarith [a.property.1]⟩⟩

private theorem heightEmbedding {f : WidthTwo → unitInterval}
    (hc : Continuous f) (hi : Injective f) : IsEmbedding f :=
  (hc.isClosedEmbedding hi).isEmbedding

theorem bottomHeight_embedding : IsEmbedding bottomHeight :=
  heightEmbedding (by unfold bottomHeight; fun_prop)
    (fun a b h => Subtype.ext (by
      have he := congrArg (fun t : unitInterval => (t : ℝ)) h
      change (a : ℝ) / 8 = (b : ℝ) / 8 at he
      linarith))

theorem topHeight_embedding : IsEmbedding topHeight :=
  heightEmbedding (by unfold topHeight; fun_prop)
    (fun a b h => Subtype.ext (by
      have he := congrArg (fun t : unitInterval => (t : ℝ)) h
      change 1 - (a : ℝ) / 8 = 1 - (b : ℝ) / 8 at he
      linarith))

variable {P : Type} [TopologicalSpace P] (U : Opens P)

def bottomStrip (z : P × WidthTwo) : W U :=
  ⟨(z.1, bottomHeight z.2), Or.inl (by
    change (z.2 : ℝ) / 8 < 1
    linarith [z.2.property.2])⟩

def topStrip (z : U × WidthTwo) : W U :=
  ⟨(z.1.val, topHeight z.2), Or.inr z.1.property⟩

theorem bottomStrip_embedding : IsEmbedding (bottomStrip U) := by
  apply (IsEmbedding.subtypeVal (p := (· ∈ CappedCylinder (U : Set P)))).of_comp_iff.mp
  exact IsEmbedding.id.prodMap bottomHeight_embedding

theorem topStrip_embedding : IsEmbedding (topStrip U) := by
  apply (IsEmbedding.subtypeVal (p := (· ∈ CappedCylinder (U : Set P)))).of_comp_iff.mp
  exact IsEmbedding.subtypeVal.prodMap topHeight_embedding

/-- The actual vertical level on the capped cylinder. -/
def level (x : W U) : ℝ := (x.val.2 : ℝ)

theorem continuous_level : Continuous (level U) :=
  continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)

theorem bottomStrip_level (z : P × WidthTwo) :
    level U (bottomStrip U z) = (z.2 : ℝ) / 8 := rfl

theorem topStrip_level (z : U × WidthTwo) :
    level U (topStrip U z) = 1 - (z.2 : ℝ) / 8 := rfl

theorem strips_separated : SeparatedNhds (range (bottomStrip U)) (range (topStrip U)) := by
  refine ⟨level U ⁻¹' Iio (1/2), level U ⁻¹' Ioi (1/2),
    isOpen_Iio.preimage (continuous_level U), isOpen_Ioi.preimage (continuous_level U),
    ?_, ?_, ?_⟩
  · rintro _ ⟨⟨p,a⟩, rfl⟩
    change (a : ℝ) / 8 < 1/2
    linarith [a.property.2]
  · rintro _ ⟨⟨u,a⟩, rfl⟩
    change 1/2 < 1 - (a : ℝ) / 8
    linarith [a.property.2]
  · refine disjoint_left.mpr fun x hx hy => ?_
    change level U x < 1/2 at hx
    change 1/2 < level U x at hy
    exact (not_lt_of_ge hy.le) hx

private theorem combined_embedding :
    IsEmbedding (Sum.elim (bottomStrip U) (topStrip U) ∘ Homeomorph.sumProdDistrib) :=
  ((bottomStrip_embedding U).sumElim_of_separatedNhds
    (topStrip_embedding U) (strips_separated U)).comp Homeomorph.sumProdDistrib.isEmbedding

/-- The one width-two collar used on the literal capped ambient manifold. -/
def boundaryCollar : BoundaryCollar U where
  map := ⟨_, (combined_embedding U).continuous⟩
  embedding := combined_embedding U
  base_bottom p := by
    apply Subtype.ext
    exact Prod.ext rfl (Subtype.ext (by change (0 : ℝ) / 8 = 0; norm_num))
  base_top u := by
    apply Subtype.ext
    exact Prod.ext rfl (Subtype.ext (by change 1 - (0 : ℝ) / 8 = 1; norm_num))

theorem boundaryCollar_inl (p : P) (a : WidthTwo) :
    (boundaryCollar U).map (Sum.inl p, a) = bottomStrip U (p,a) := rfl

theorem boundaryCollar_inr (u : U) (a : WidthTwo) :
    (boundaryCollar U).map (Sum.inr u, a) = topStrip U (u,a) := rfl

theorem boundaryCollar_disjoint :
    Disjoint (range fun z : P × WidthTwo => (boundaryCollar U).map (Sum.inl z.1,z.2))
      (range fun z : U × WidthTwo => (boundaryCollar U).map (Sum.inr z.1,z.2)) :=
  (strips_separated U).disjoint

/-- A point is in the bottom strip exactly when its cylinder level is at most
one quarter. The horizontal coordinate is unrestricted. -/
theorem range_bottomStrip :
    range (bottomStrip U) = level U ⁻¹' Iic (1/4) := by
  ext x
  constructor
  · rintro ⟨⟨p,a⟩, rfl⟩
    change (a : ℝ) / 8 ≤ 1/4
    linarith [a.property.2]
  · intro hx
    change level U x ≤ 1/4 at hx
    have hx0 : 0 ≤ level U x := x.val.2.property.1
    let a : WidthTwo := ⟨8 * level U x, ⟨by linarith, by linarith⟩⟩
    refine ⟨(x.val.1, a), Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
    change 8 * level U x / 8 = level U x
    ring

/-- The top strip lies over the actual open cap and reaches down to
cylinder level three quarters. -/
theorem range_topStrip :
    range (topStrip U) = (fun x : W U => x.val.1) ⁻¹' (U : Set P) ∩
      level U ⁻¹' Ici (3/4) := by
  ext x
  constructor
  · rintro ⟨⟨u,a⟩, rfl⟩
    refine ⟨u.property, ?_⟩
    change 3/4 ≤ 1 - (a : ℝ) / 8
    linarith [a.property.2]
  · rintro ⟨hxU, hx⟩
    change 3/4 ≤ level U x at hx
    have hx1 : level U x ≤ 1 := x.val.2.property.2
    let a : WidthTwo := ⟨8 * (1 - level U x), ⟨by linarith, by linarith⟩⟩
    refine ⟨(⟨x.val.1, hxU⟩, a), Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
    change 1 - 8 * (1 - level U x) / 8 = level U x
    ring

theorem range_boundaryCollar :
    range (boundaryCollar U).map = range (bottomStrip U) ∪ range (topStrip U) := by
  ext x
  constructor
  · rintro ⟨⟨p | u,a⟩, rfl⟩
    · exact Or.inl (mem_range_self (p,a))
    · exact Or.inr (mem_range_self (u,a))
  · rintro (⟨⟨p,a⟩, rfl⟩ | ⟨⟨u,a⟩, rfl⟩)
    · exact mem_range_self (Sum.inl p, a)
    · exact mem_range_self (Sum.inr u, a)

/-- The range includes an ambient open neighborhood of the actual two faces. -/
theorem cylinderBoundary_subset_interior_collar :
    H2F.cylinderBoundary U ⊆ interior (range (boundaryCollar U).map) := by
  let B := level U ⁻¹' Iio (1/4)
  let T := (fun x : W U => x.val.1) ⁻¹' (U : Set P) ∩ level U ⁻¹' Ioi (3/4)
  have hB : IsOpen B := isOpen_Iio.preimage (continuous_level U)
  have hT : IsOpen T := (U.isOpen.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_Ioi.preimage (continuous_level U))
  have hsub : B ∪ T ⊆ range (boundaryCollar U).map := by
    rw [range_boundaryCollar, range_bottomStrip, range_topStrip]
    rintro x (hx | ⟨hxU, hx⟩)
    · exact Or.inl ((show level U x < 1/4 from hx).le)
    · exact Or.inr ⟨hxU, (show 3/4 < level U x from hx).le⟩
  apply Subset.trans _ (interior_maximal hsub (hB.union hT))
  rintro x (⟨p, rfl⟩ | ⟨u, rfl⟩)
  · exact Or.inl (show (0 : ℝ) < 1/4 by norm_num)
  · exact Or.inr ⟨u.property, show (3/4 : ℝ) < 1 by norm_num⟩

theorem boundaryCollar_nonempty : Nonempty (BoundaryCollar U) := ⟨boundaryCollar U⟩

end Poincare4D.A2X
