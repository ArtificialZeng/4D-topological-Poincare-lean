import H2KRidgeDepth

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

def yCutModel : CutRole → Set (ℝ × ℝ)
  | .first => {z | 0 ≤ z.2 ∧ 0 ≤ z.1}
  | .middle => {z | 0 ≤ z.2 ∧ z.1 ≤ 0}
  | .finish => ∅

def qCutModel : CutRole → Set (ℝ × ℝ)
  | .first => ∅
  | .middle => {z | 0 ≤ z.2 ∧ 0 ≤ z.1}
  | .finish => {z | 0 ≤ z.2 ∧ z.1 ≤ 0}

def zCutModel : CutRole → Set (ℝ × ℝ)
  | .first => {z | 0 ≤ z.2 ∧ 0 ≤ z.1}
  | .middle => {z | 0 ≤ z.2}
  | .finish => {z | 0 ≤ z.2 ∧ z.1 ≤ 0}

private theorem unpushedYQZ (O : AnchoredOutput seed) (i : ℕ) (k : CutRole)
    {x : W U} (hx : x ∈ cutZone O i k) (c g : ℝ)
    (hc : c = (a3TailDepth O (cutIndex O i k)).value x) :
    let w := canonicalWindows O
    ((0 ≤ g ∧ x ∈ w.Y i) ↔ (c,g) ∈ yCutModel k) ∧
    ((0 ≤ g ∧ x ∈ w.Q i) ↔ (c,g) ∈ qCutModel k) ∧
    ((0 ≤ g ∧ x ∈ w.whole i) ↔ (c,g) ∈ zCutModel k) := by
  let w := canonicalWindows O
  have hfm := ((canonical_selection O).1.2.2.1 i).1
  have hmf := ((canonical_selection O).1.2.2.1 i).2.1
  let D := a3TailDepth O (cutIndex O i k)
  have ht : x ∈ tail w (cutIndex O i k) ↔ 0 ≤ c := hc ▸ D.tail_iff x
  have hI : x ∉ interior (tail w (cutIndex O i k)) ↔ c ≤ 0 := by
    rw [← not_lt]
    exact hc ▸ not_congr (D.interior_iff x)
  cases k
  · have hn : x ∉ tail w (w.middle i) := hx
    have hm : x ∉ interior (tail w (w.middle i)) := fun h => hn (interior_subset h)
    have he : x ∉ interior (tail w (w.finish i)) := fun h => hn (interior_subset (e1a_nested_interior O hmf (interior_subset h)))
    change x ∈ tail w (w.first i) ↔ 0 ≤ c at ht
    change ((0 ≤ g ∧ (x ∈ tail w (w.first i) ∧ x ∉ interior (tail w (w.middle i)))) ↔
        0 ≤ g ∧ 0 ≤ c) ∧
      ((0 ≤ g ∧ (x ∈ tail w (w.middle i) ∧ x ∉ interior (tail w (w.finish i)))) ↔ False) ∧
      ((0 ≤ g ∧ (x ∈ tail w (w.first i) ∧ x ∉ interior (tail w (w.finish i)))) ↔
        0 ≤ g ∧ 0 ≤ c)
    simp [ht,hm,he,hn]
  · have hm : x ∈ tail w (w.first i) := interior_subset hx.1
    have he : x ∉ interior (tail w (w.finish i)) := fun h => hx.2 (interior_subset h)
    change x ∈ tail w (w.middle i) ↔ 0 ≤ c at ht
    change x ∉ interior (tail w (w.middle i)) ↔ c ≤ 0 at hI
    change ((0 ≤ g ∧ (x ∈ tail w (w.first i) ∧ x ∉ interior (tail w (w.middle i)))) ↔
        0 ≤ g ∧ c ≤ 0) ∧
      ((0 ≤ g ∧ (x ∈ tail w (w.middle i) ∧ x ∉ interior (tail w (w.finish i)))) ↔
        0 ≤ g ∧ 0 ≤ c) ∧
      ((0 ≤ g ∧ (x ∈ tail w (w.first i) ∧ x ∉ interior (tail w (w.finish i)))) ↔ 0 ≤ g)
    simp [ht,hm,he,hI]
  · have hm : x ∈ interior (tail w (w.middle i)) := hx
    have hm' : x ∈ tail w (w.middle i) := interior_subset hm
    have hh : x ∈ tail w (w.first i) := interior_subset (e1a_nested_interior O hfm hm')
    change x ∉ interior (tail w (w.finish i)) ↔ c ≤ 0 at hI
    change ((0 ≤ g ∧ (x ∈ tail w (w.first i) ∧ x ∉ interior (tail w (w.middle i)))) ↔ False) ∧
      ((0 ≤ g ∧ (x ∈ tail w (w.middle i) ∧ x ∉ interior (tail w (w.finish i)))) ↔
        0 ≤ g ∧ c ≤ 0) ∧
      ((0 ≤ g ∧ (x ∈ tail w (w.first i) ∧ x ∉ interior (tail w (w.finish i)))) ↔
        0 ≤ g ∧ c ≤ 0)
    simp [hm,hm',hh,hI]

def rawY (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  smoothImage O i (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le)

def rawQ (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  smoothImage O i (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le)

def rawZ (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  smoothImage O i (Subset.rfl : whole O i ⊆ whole O i)

private theorem end_band_of_depth (O : AnchoredOutput seed) (i : ℕ) (s : Bool)
    {x : W U} (hx : x ∈ ridgeRegion O i s) (h : 0 ≤ ridgeDepth O i s x) :
    x ∈ endReadBand (squeezeScale O i) s := by
  cases s
  · exact ⟨sub_nonneg.1 h,hx.2.le⟩
  · exact ⟨hx.1,hx.2.1.le,sub_nonneg.1 h⟩

theorem rawYQZ_read {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C : Set (W U)}
    (D : RidgeDepthData O i j C) (hc : C ⊆ germRegion O i j) {x : W U} (hx : x ∈ C) :
    let p := (D.cut x,ridgeDepth O i j.1 x)
    (x ∈ rawY O i ↔ p ∈ yCutModel j.2) ∧ (x ∈ rawQ O i ↔ p ∈ qCutModel j.2) ∧
      (x ∈ rawZ O i ↔ p ∈ zCutModel j.2) := by
  rw [rawY,rawQ,rawZ,smoothImage_germ_read O i _ (hc hx),smoothImage_germ_read O i _ (hc hx),
    smoothImage_germ_read O i _ (hc hx)]
  by_cases h : 0 ≤ ridgeDepth O i j.1 x
  · exact unpushedYQZ O i j.2 (hc hx).2 _ _ (D.read ⟨hx,end_band_of_depth O i j.1 (hc hx).1 h⟩)
  · rcases j with ⟨s,k⟩
    cases k <;> simp [yCutModel,qCutModel,zCutModel,h]

end Poincare4D.H2K
