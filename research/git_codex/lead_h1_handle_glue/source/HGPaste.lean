import HGBasic

/-! Finite closed pasting, including all laws of a stratum-preserving retraction. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {A B ι : Type*} [TopologicalSpace A] [TopologicalSpace B] [Finite ι]

/-- Finite closed pasting with an explicit equality on every piece. -/
def hg_closedPaste (C : ι → Set A) (hc : ∀ i, IsClosed (C i))
    (hcover : ⋃ i, C i = univ) (f : ∀ i, C(C i, B))
    (hagree : ∀ i j x (hi : x ∈ C i) (hj : x ∈ C j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    C(A, B) where
  toFun := Set.liftCover C (fun i => f i) hagree hcover
  continuous_toFun := by
    apply continuous_iff_isClosed.mpr
    intro s hs
    rw [Set.preimage_liftCover]
    exact isClosed_iUnion_of_finite (fun i => (hc i).isClosedMap_subtype_val _
      (hs.preimage (f i).continuous))

lemma hg_closedPaste_apply (C : ι → Set A) (hc : ∀ i, IsClosed (C i))
    (hcover : ⋃ i, C i = univ) (f : ∀ i, C(C i, B))
    (hagree : ∀ i j x (hi : x ∈ C i) (hj : x ∈ C j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩)
    (i : ι) (x : C i) : hg_closedPaste C hc hcover f hagree x = f i x :=
  Set.liftCover_coe (f := fun i => f i) (hf := hagree) (hS := hcover) x

/-- Pasting applies to homotopies because the time-product pieces are closed. -/
theorem hg_paste_homotopies (C : ι → Set A) (hc : ∀ i, IsClosed (C i))
    (hcover : ⋃ i, C i = univ) (H : ∀ i, C(unitInterval × C i, B))
    (hagree : ∀ i j t x (hi : x ∈ C i) (hj : x ∈ C j),
      H i (t, ⟨x, hi⟩) = H j (t, ⟨x, hj⟩)) :
    ∃ K : C(unitInterval × A, B), ∀ i t (x : C i), K (t, x) = H i (t, x) := by
  let D : ι → Set (unitInterval × A) := fun i => Prod.snd ⁻¹' C i
  have hd : ∀ i, IsClosed (D i) := fun i => (hc i).preimage continuous_snd
  have hdcover : ⋃ i, D i = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx : x.2 ∈ ⋃ i, C i := hcover ▸ mem_univ x.2
    rcases mem_iUnion.mp hx with ⟨i, hi⟩
    exact ⟨i, hi⟩
  let f : ∀ i, C(D i, B) := fun i =>
    ⟨fun x => H i (x.val.1, ⟨x.val.2, x.property⟩),
      (H i).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))⟩
  have ha : ∀ i j x (hi : x ∈ D i) (hj : x ∈ D j),
      f i ⟨x, hi⟩ = f j ⟨x, hj⟩ := fun i j x hi hj => hagree i j x.1 x.2 hi hj
  refine ⟨hg_closedPaste D hd hdcover f ha, ?_⟩
  intro i t x
  exact hg_closedPaste_apply D hd hdcover f ha i ⟨(t, x.val), x.property⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Local proof data on one closed patch of the global trace. -/
structure HGLocalRetraction (T S : Set (W U)) (C : Set T) where
  homotopy : C(unitInterval × C, W U)
  initial : ∀ x : C, homotopy (0, x) = x.val.val
  stays : ∀ t (x : C), homotopy (t, x) ∈ T
  ends : ∀ x : C, homotopy (1, x) ∈ S
  fixes : ∀ t (x : C), x.val.val ∈ S → homotopy (t, x) = x.val.val
  bottom : ∀ t (x : C), x.val.val ∈ range (bottom (U : Set P)) →
    homotopy (t, x) ∈ range (bottom (U : Set P))
  top : ∀ t (x : C), x.val.val ∈ range (top (U : Set P)) →
    homotopy (t, x) ∈ range (top (U : Set P))

/-- All retraction and stratum laws survive finite closed pasting. -/
theorem hg_stratRetract_of_closed_patches {T S : Set (W U)} (hST : S ⊆ T)
    (C : ι → Set T) (hc : ∀ i, IsClosed (C i)) (hcover : ⋃ i, C i = univ)
    (L : ∀ i, HGLocalRetraction T S (C i))
    (hagree : ∀ i j t x (hi : x ∈ C i) (hj : x ∈ C j),
      (L i).homotopy (t, ⟨x, hi⟩) = (L j).homotopy (t, ⟨x, hj⟩)) :
    StratRetract U T S := by
  obtain ⟨K, hK⟩ := hg_paste_homotopies C hc hcover (fun i => (L i).homotopy) hagree
  have hmem (x : T) : ∃ i, x ∈ C i := mem_iUnion.mp (hcover ▸ mem_univ x)
  refine ⟨hST, K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hmem x
    exact (hK i 0 ⟨x, hi⟩).trans ((L i).initial ⟨x, hi⟩)
  · intro t x
    obtain ⟨i, hi⟩ := hmem x
    rw [hK i t ⟨x, hi⟩]
    exact (L i).stays t ⟨x, hi⟩
  · intro x
    obtain ⟨i, hi⟩ := hmem x
    rw [hK i 1 ⟨x, hi⟩]
    exact (L i).ends ⟨x, hi⟩
  · intro t x hx
    obtain ⟨i, hi⟩ := hmem x
    exact (hK i t ⟨x, hi⟩).trans ((L i).fixes t ⟨x, hi⟩ hx)
  · intro t x hx
    obtain ⟨i, hi⟩ := hmem x
    rw [hK i t ⟨x, hi⟩]
    exact (L i).bottom t ⟨x, hi⟩ hx
  · intro t x hx
    obtain ⟨i, hi⟩ := hmem x
    rw [hK i t ⟨x, hi⟩]
    exact (L i).top t ⟨x, hi⟩ hx

end Poincare4D.H1.Handle
