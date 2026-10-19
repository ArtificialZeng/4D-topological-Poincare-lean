import ExtensionSliceCharts

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport

variable {S : Type} [TopologicalSpace S]

/-- Literal original native product level, including its endpoint. -/
abbrev NativeProductLevel (f : S × unitInterval → ℝ) (c : ℝ) :=
  {q : S × unitInterval // f q=c}

/-- The actual real height, without clipping or changing its point set. -/
def nativeProductCoordinates (q : S × unitInterval) : S × ℝ := (q.1,q.2.val)

theorem nativeProductCoordinates_continuous :
    Continuous (nativeProductCoordinates (S := S)) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

/-- A genuinely open part of the original native level. -/
def nativeExtensionLevelOpen (f : S × unitInterval → ℝ) (c : ℝ) (V : Opens (S × ℝ)) :
    Opens (NativeProductLevel f c) :=
  ⟨{q | nativeProductCoordinates q.val ∈ V},
    V.isOpen.preimage (nativeProductCoordinates_continuous.comp continuous_subtype_val)⟩

/-- The positive extension slice and the corresponding OPEN portion of the
original native level are literally homeomorphic. The half-strip bound
makes the reverse real height a genuine original unitInterval point. -/
def nativeExtensionSliceHomeomorph
    (f : S × unitInterval → ℝ) (c : ℝ) (V : Opens (S × ℝ))
    (hV : (V : Set (S × ℝ)) ⊆ {z : S × ℝ | z.2<1/2})
    (G : S × ℝ → ℝ)
    (heq : ∀ q : S × unitInterval, nativeProductCoordinates q ∈ V →
      G (nativeProductCoordinates q)=f q) :
    nativeExtensionLevelOpen f c V ≃ₜ ExtensionSlice V G c := by
  let t (z : ExtensionSlice V G c) : unitInterval :=
    ⟨z.val.val.2,z.property.2,by have hz : z.val.val.2<1/2 := hV z.val.property; linarith⟩
  let q (z : ExtensionSlice V G c) : S × unitInterval := (z.val.val.1,t z)
  have hq (z : ExtensionSlice V G c) : nativeProductCoordinates (q z)=z.val.val := rfl
  have hqlevel (z : ExtensionSlice V G c) : f (q z)=c := by
    have h := heq (q z) (by rw [hq]; exact z.val.property)
    rw [hq] at h
    exact h.symm.trans z.property.1
  exact {
    toFun := fun z => ⟨⟨nativeProductCoordinates z.val.val,z.property⟩,
      (heq z.val.val z.property).trans z.val.property,z.val.val.2.property.1⟩
    invFun := fun z => ⟨⟨q z,hqlevel z⟩,by change nativeProductCoordinates (q z)∈V; rw [hq]; exact z.val.property⟩
    left_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext rfl (Subtype.ext rfl)
    right_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      rfl
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact nativeProductCoordinates_continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _) }

end Poincare4D.ActualRegularMiddleLevelBoundary
