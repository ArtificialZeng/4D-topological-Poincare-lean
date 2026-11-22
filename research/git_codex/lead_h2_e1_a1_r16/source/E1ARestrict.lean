import E1AAtlas

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport
open CompactTriadInterface (Corner5 triadModel)

abbrev ShellE := Euclidean4 × EuclideanSpace ℝ (Fin 1)
abbrev shellEuclidean := 𝓘(ℝ, ShellE)

theorem mem_triad_range (z : ShellE) :
    z ∈ range triadModel ↔ 0 ≤ z.1 0 ∧ 0 ≤ z.2 0 := by
  change z ∈ range (fun t : Corner5 => (t.1.val, t.2.val)) ↔ _
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.1.property, t.2.property⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨(⟨z.1,h₁⟩,⟨z.2,h₂⟩), rfl⟩

theorem mem_native_range (z : ShellE) :
    z ∈ range nativeModel ↔ 0 ≤ z.2 0 := by
  change z ∈ range (fun t : Euclidean4 × EuclideanHalfSpace 1 => (t.1, t.2.val)) ↔ _
  constructor
  · rintro ⟨t,rfl⟩
    exact t.2.property
  · intro h
    exact ⟨(z.1,⟨z.2,h⟩),rfl⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Restrict ambient Euclidean coordinates to the literal quadrant on the
shell. The chart extends through the cut in the ambient cylinder. -/
def shellLocalChartOfRestriction {S C : Set (W U)} (x : S)
    (e : PartialHomeomorph (W U) ShellE) (D : Opens (W U)) (V : Opens ShellE)
    (hD : e.source = D) (hx : x.val ∈ e.source)
    (hs : ∀ y ∈ e.source, y ∈ S ↔ e y ∈ range triadModel)
    (hV : e.target ∩ range triadModel = (V : Set ShellE) ∩ range triadModel)
    (hf : ContMDiffOn nativeModel shellEuclidean ∞ e e.source)
    (hi : ContMDiffOn shellEuclidean nativeModel ∞ e.symm e.target)
    (hc : ((e x.val).1 0 = 0 ∧ (e x.val).2 0 = 0) ↔ x.val ∈ C) :
    ShellLocalChart C x := by
  classical
  let A : Set S := Subtype.val ⁻¹' e.source
  let B : Set Corner5 := triadModel ⁻¹' V
  have ht (z : Corner5) (hz : z ∈ B) : triadModel z ∈ e.target := by
    have hzr : triadModel z ∈ range triadModel := mem_range_self z
    exact (show triadModel z ∈ e.target ∩ range triadModel by rw [hV]; exact ⟨hz,hzr⟩).1
  have hG (z : Corner5) (hz : z ∈ B) : e.symm (triadModel z) ∈ S := by
    have hz' := ht z hz
    exact (hs _ (e.map_target hz')).2 (by rw [e.right_inv hz']; exact mem_range_self _)
  let F : S → Corner5 := fun y => triadModel.symm (e y.val)
  let G : Corner5 → S := fun z => if hz : z ∈ B then ⟨e.symm (triadModel z),hG z hz⟩ else x
  have hFread (y : S) (hy : y ∈ A) : triadModel (F y) = e y.val :=
    triadModel.right_inv ((hs _ hy).1 y.property)
  have hGread (z : Corner5) (hz : z ∈ B) : (G z).val = e.symm (triadModel z) := by
    simp only [G, dite_eq_left hz]
  have hFc : MapsTo F A B := by
    intro y hy
    change triadModel (F y) ∈ V
    rw [hFread y hy]
    have hy' : e y.val ∈ e.target ∩ range triadModel := ⟨e.map_source hy,(hs _ hy).1 y.property⟩
    rw [hV] at hy'
    exact hy'.1
  have hGc : MapsTo G B A := by
    intro z hz
    change (G z).val ∈ e.source
    rw [hGread z hz]
    exact e.map_target (ht z hz)
  let chart : OpenPartialHomeomorph S Corner5 :=
    { toPartialEquiv :=
        { toFun := F
          invFun := G
          source := A
          target := B
          map_source' := hFc
          map_target' := hGc
          left_inv' := fun y hy => Subtype.ext (by rw [hGread _ (hFc hy), hFread y hy, e.left_inv hy])
          right_inv' := fun z hz => triadModel.injective (by
            rw [hFread _ (hGc hz), hGread z hz, e.right_inv (ht z hz)]) }
      open_source := continuous_subtype_val.isOpen_preimage _ (hD ▸ D.isOpen)
      open_target := triadModel.continuous.isOpen_preimage _ V.isOpen
      continuousOn_toFun :=
        triadModel.continuousOn_symm.comp (e.continuousOn.comp continuous_subtype_val.continuousOn
          (fun _ hy => hy)) (t := range triadModel) (fun y hy => (hs _ hy).1 y.property)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        apply continuous_induced_rng.mpr
        change Continuous (B.domRestrict (fun z => (G z).val))
        rw [← continuousOn_iff_continuous_domRestrict]
        exact (e.continuousOn_symm.comp triadModel.continuous.continuousOn ht).congr hGread }
  refine ⟨chart,hx,D,e,?_,?_,?_,?_,?_⟩
  · simpa only [hD] using hf
  · intro y hy
    change y.val ∈ (D : Set (W U))
    rw [← hD]
    exact hy
  · exact fun y hy => (hFread y hy).symm
  · exact (hi.comp triadModel.contMDiff.contMDiffOn ht).congr hGread
  · change ((triadModel (F x)).1 0 = 0 ∧ (triadModel (F x)).2 0 = 0) ↔ _
    rw [hFread x hx]
    exact hc

end Poincare4D.H2F
