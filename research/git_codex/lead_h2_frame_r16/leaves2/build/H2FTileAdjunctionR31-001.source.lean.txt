import H2FB3AfterR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.H2F
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts B2S
open CompactTriadInterface (Handle Foot)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : Crit S}

def cutSublevelR31 (J : NativeCutR2 S p) : Set (W U) := Z.carrier ∩ S.f ⁻¹' Iic J.above

/-- Topological adjunction to the actual after-sublevel. The separate
remaining R5.1 supply constructs the smooth collars and marks on it. -/
def nativeCutAdjunctionR31 (J : NativeCutR2 S p) (hs : NativeCutOnlyFootR3 J) :
    AdjunctionSpace (Subtype.val : Foot (Index S p) → Handle (Index S p)) J.foot ≃ₜ cutSublevelR31 J := by
  let I := cutSublevelR31 J
  have ho : J.before.carrier ⊆ I := by
    change J.before.carrier ⊆ Z.carrier ∩ S.f ⁻¹' Iic J.above
    rw [J.carrier_eq]
    exact subset_union_left
  have hc : range J.cell ⊆ I := by
    change range J.cell ⊆ Z.carrier ∩ S.f ⁻¹' Iic J.above
    rw [J.carrier_eq]
    exact subset_union_right
  let old : C(J.before.spaces.X,I) :=
    ⟨fun x => ⟨J.before.final x,ho (mem_range_self x)⟩,J.before.final.continuous.subtype_mk _⟩
  let cells : C(Handle (Index S p),I) :=
    ⟨fun x => ⟨J.cell x,hc (mem_range_self x)⟩,J.cell.continuous.subtype_mk _⟩
  let g := Sum.elim cells old
  letI : CompactSpace J.before.spaces.X := J.before.triad.compact
  have hg : Continuous g := Continuous.sumElim cells.continuous old.continuous
  have hsurj : Surjective g := by
    intro x
    have hx : x.val ∈ J.before.carrier ∪ range J.cell := J.carrier_eq ▸ x.property
    rcases hx with ⟨a,ha⟩ | ⟨q,hq⟩
    · exact ⟨Sum.inr a,Subtype.ext ha⟩
    · exact ⟨Sum.inl q,Subtype.ext hq⟩
  have hiC : Injective (g ∘ Sum.inl) := fun a b h => J.cell_embedding.injective (congrArg Subtype.val h)
  have hiO : Injective (g ∘ Sum.inr) := fun a b h => J.before.final_embedding.injective (congrArg Subtype.val h)
  have hcross (q : Handle (Index S p)) (a : J.before.spaces.X) :
      g (Sum.inl q) = g (Sum.inr a) ↔ ∃ f : Foot (Index S p), f.val = q ∧ J.foot f = a := by
    constructor
    · intro e
      have he : J.cell q = J.before.final a := congrArg Subtype.val e
      let f : Foot (Index S p) := ⟨q,hs _ ⟨a,he.symm⟩⟩
      exact ⟨f,rfl,J.before.final_embedding.injective ((J.seam f).symm.trans he)⟩
    · rintro ⟨f,rfl,rfl⟩
      exact Subtype.ext (J.seam f)
  exact adjunctionHomeomorphOfFibers Subtype.val J.foot g
    (hg.isClosedMap.isQuotientMap hg hsurj) hiC hiO hcross

end Poincare4D.H2F
