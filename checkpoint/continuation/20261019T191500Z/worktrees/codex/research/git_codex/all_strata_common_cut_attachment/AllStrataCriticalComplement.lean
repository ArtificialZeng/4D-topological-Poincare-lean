import AllStrataEndTrace

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.AllStrataCommonCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open HCCommonEndCutContract CommonEndCutProducer
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- The actual isolation data consumed here allows every same-value critical
point on every stratum. It does not require regularity of either whole end band. -/
structure IsolatedBand (F : JointFamily U g f₀ f₁ u v N) (c ε : ℝ) : Prop where
  in_original_slab : Icc (c-ε) (c+ε) ⊆ Icc u v
  interior : ∀z,g z∈Icc (c-ε) (c+ε) →
    IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z → g z=c
  bottom : ∀x,f₀ x∈Icc (c-ε) (c+ε) → IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x → f₀ x=c
  top : ∀x,f₁ x∈Icc (c-ε) (c+ε) → IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x → f₁ x=c

namespace CutFamily
variable (T : CutFamily F c ε)

theorem isClosedEmbedding_allCellMap [T2Space P] : IsClosedEmbedding T.allCellMap := by
  let := indexFintype F c
  exact T.continuous_allCellMap.isClosedEmbedding T.allCellMap_injective

theorem complement_isOpen [T2Space P] : IsOpen (range T.allCellMap)ᶜ :=
  T.isClosedEmbedding_allCellMap.isClosed_range.isOpen_compl

/-- The first flow input: all ambient critical points in the isolated band lie
in the actually constructed union, not in an assumed removed neighborhood. -/
theorem interior_critical_captured (B : IsolatedBand F c ε)
    (z : CappedCylinder (U:Set P)) (hz : g z∈Icc (c-ε) (c+ε))
    (hc : IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z) :
    z∈range T.allCellMap := by
  let p : InteriorAt (g:=g) (u:=u) (v:=v) c :=
    ⟨⟨z,B.in_original_slab hz,hc⟩,B.interior z hz hc⟩
  exact ⟨⟨.inl p,cellOrigin F c (.inl p)⟩,T.cellMap_origin (.inl p)⟩

theorem bottom_critical_captured (B : IsolatedBand F c ε)
    (x : P) (hx : f₀ x∈Icc (c-ε) (c+ε))
    (hc : IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x) :
    bottom (U:Set P) x∈range T.allCellMap := by
  let p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c :=
    ⟨⟨x,B.in_original_slab hx,hc⟩,B.bottom x hx hc⟩
  exact ⟨⟨.inr (.inl p),cellOrigin F c (.inr (.inl p))⟩,T.cellMap_origin (.inr (.inl p))⟩

theorem top_critical_captured (B : IsolatedBand F c ε)
    (x : U) (hx : f₁ x∈Icc (c-ε) (c+ε))
    (hc : IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) :
    top (U:Set P) x∈range T.allCellMap := by
  let p : TopAt (f₁:=f₁) (u:=u) (v:=v) c :=
    ⟨⟨x,B.in_original_slab hx,hc⟩,B.top x hx hc⟩
  exact ⟨⟨.inr (.inr p),cellOrigin F c (.inr (.inr p))⟩,T.cellMap_origin (.inr (.inr p))⟩

theorem regular_off_cells (B : IsolatedBand F c ε) :
    (∀z,g z∈Icc (c-ε) (c+ε) → z∉range T.allCellMap →
      ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z) ∧
    (∀x,f₀ x∈Icc (c-ε) (c+ε) → bottom (U:Set P) x∉range T.allCellMap →
      ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x) ∧
    (∀x,f₁ x∈Icc (c-ε) (c+ε) → top (U:Set P) x∉range T.allCellMap →
      ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) :=
  ⟨fun z hz hn hc => hn (T.interior_critical_captured B z hz hc),
    fun x hx hn hc => hn (T.bottom_critical_captured B x hx hc),
    fun x hx hn hc => hn (T.top_critical_captured B x hx hc)⟩

end CutFamily
#print axioms CutFamily.regular_off_cells
end Poincare4D.AllStrataCommonCut
