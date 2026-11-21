import H67ExchangeGeometryR3
import H345H6R4

/-! Construct the frozen live port from geometry at the exact carrier.
The crossing point and matching are read from the charts and the live delta. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H67.R4

open OriginalCountableMorseDecomposition Section10Skeleton Section10H6
open H1.Handle.H1F H2F H2R5 H2R5Port H2R5PortBridge H3 H345 H7S

open Poincare4D.H67.R3
open Poincare4D.H345.R2 (H4Read)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {O : H1.H1Output R} {B : BlueprintR21 O} {Φ : FlowExportR3 B}
  {Pk : PackageR3 B Φ} {H : R2.H4Read Pk}

theorem removed_compact (F : H345.R4.Action Pk H) (i : ℕ) : IsCompact (F.removed i) := by
  unfold H345.R4.Action.removed
  apply isCompact_iUnion
  intro k
  apply IsCompact.image _ ((F.h5.b.Bmove i).map 1).continuous
  change IsCompact ((B.Bexport i).canonical.threeTrace ((B.Bexport i).d k))
  exact isCompact_range ((B.Bexport i).canonical.final.continuous.comp
    ((B.Bexport i).canonical.triad.filtration.threeLayer.cells.continuous.comp
      (continuous_const.prodMk continuous_id)))

theorem added_compact (F : H345.R4.Action Pk H) (i : ℕ) : IsCompact (F.added i) :=
  removed_compact F (i + 1)

/-- Intrinsic charts and collars of the specified marked carrier. -/
def ExchangeTopLeaf (Z : RelTriad U) : Prop := Nonempty (TopCertificate Z)

/-- A topological collar and handle chart presentation on the specified marked
carrier. The two sphere equalities read the actual live action. -/
structure ExchangeChartRead (F : H345.R4.Action Pk H) (i : ℕ) (Z : RelTriad U) where
  presentation : CancellingPresentation Z
  threeIndex : Fin presentation.three ≃ Fin (B.core.raw.Xhandles i).three
  twoIndex : Fin presentation.two ≃ AIndex Pk.T i
  descending_eq : ∀ k, presentation.attachingSphere k = F.descending i (threeIndex k)
  ascending_eq : ∀ j, presentation.beltSphere j = F.ascending i (twoIndex j)

def ExchangeChartLeaf (F : H345.R4.Action Pk H) (i : ℕ) (Z : RelTriad U) : Prop :=
  Nonempty (ExchangeChartRead F i Z)

theorem chartPoint_mem {F : H345.R4.Action Pk H} {i : ℕ} {Z : RelTriad U}
    (D : ExchangeChartRead F i Z) (k : Fin D.presentation.three) :
    D.presentation.keptPoint k ∈ F.descending i (D.threeIndex k) ∩
      F.ascending i (D.twoIndex (D.presentation.matching k)) := by
  rw [← D.descending_eq, ← D.ascending_eq]
  exact keptPoint_on_spheres D.presentation k

theorem chartMatching_eq {F : H345.R4.Action Pk H} {i : ℕ} {Z : RelTriad U}
    (D : ExchangeChartRead F i Z) (k : Fin D.presentation.three) :
    D.twoIndex (D.presentation.matching k) = Pk.N.matching i (D.threeIndex k) := by
  by_contra h
  obtain ⟨hd, ha⟩ := chartPoint_mem D k
  exact disjoint_left.mp ((F.final_delta i _ _).2 (Ne.symm h)) hd ha

theorem chartPoint_transverse {F : H345.R4.Action Pk H} {i : ℕ} {Z : RelTriad U}
    (D : ExchangeChartRead F i Z) (k : Fin D.presentation.three) :
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.T.M2 i)
      (F.ascending i (Pk.N.matching i (D.threeIndex k))) (F.descending i (D.threeIndex k))
        (D.presentation.keptPoint k)) := by
  obtain ⟨p, hp, ht⟩ := (F.final_delta i (D.threeIndex k)
    (Pk.N.matching i (D.threeIndex k))).1 rfl
  have hm := chartPoint_mem D k
  rw [chartMatching_eq D k, hp] at hm
  exact (mem_singleton_iff.mp hm).symm ▸ ht

/-- The constructor shared by the still-active abstract exchange and the
identity exchange forced by the R3 master hypotheses. -/
def exchangeChunkOfTriad (F : H345.R4.Action Pk H) (i : ℕ) {Z : RelTriad U}
    (top : TopCertificate Z)
    (carrier : Z.carrier = exchangedCarrier (B.core.raw.z i).carrier (F.removed i) (F.added i))
    (side : Z.side = (B.core.raw.z i).side)
    (chart : ∀ (x : Z.side) (hx : x.val ∈ (B.core.raw.z i).side),
      H2R5PortH6.sideCoordinate Z x = H2R5PortH6.sideCoordinate (B.core.raw.z i) ⟨x.val,hx⟩)
    (D : ExchangeChartRead F i Z) : H345.R4.ExchangedChunk F i where
  triad := Z
  certificate := top
  exchange := carrier
  side_eq := side
  side_chart_eq := chart
  presentation := D.presentation
  threeIndex := D.threeIndex
  twoIndex := D.twoIndex
  matching_eq := chartMatching_eq D
  descending_eq := D.descending_eq
  ascending_eq := D.ascending_eq
  kept := fun k => chartMatching_eq D k ▸ chartPoint_mem D k
  kept_transverse := chartPoint_transverse D

abbrev ExchangeTriadAt (F : H345.R4.Action Pk H) (i : ℕ)
    (side : SideRetentionLeaf (B.core.raw.z i) (F.removed i) (F.added i))
    (faces : ExchangeFaceData (B.core.raw.z i)
      (exchangedCarrier (B.core.raw.z i).carrier (F.removed i) (F.added i))) : RelTriad U :=
  exchangeTriad (B.core.raw.z i) (F.removed i) (F.added i) (added_compact F i) side faces

def exchangeChunk_of_collar_and_charts (F : H345.R4.Action Pk H) (i : ℕ)
    (side : SideRetentionLeaf (B.core.raw.z i) (F.removed i) (F.added i))
    (faces : ExchangeFaceData (B.core.raw.z i)
      (exchangedCarrier (B.core.raw.z i).carrier (F.removed i) (F.added i)))
    (top : TopCertificate (ExchangeTriadAt F i side faces))
    (D : ExchangeChartRead F i (ExchangeTriadAt F i side faces)) : H345.R4.ExchangedChunk F i :=
  exchangeChunkOfTriad F i top rfl rfl (fun _ _ => rfl) D

/-- The residual geometry on the literal carrier of each actual exchange. -/
structure ExchangeLeaves (F : H345.R4.Action Pk H) where
  side : ∀ i, SideRetentionLeaf (B.core.raw.z i) (F.removed i) (F.added i)
  faces : ∀ i, ExchangeFaceData (B.core.raw.z i)
    (exchangedCarrier (B.core.raw.z i).carrier (F.removed i) (F.added i))
  top : ∀ i, TopCertificate (ExchangeTriadAt F i (side i) (faces i))
  charts : ∀ i, ExchangeChartRead F i (ExchangeTriadAt F i (side i) (faces i))

def exchangeFamily_of_h56 (F : H345.R4.Action Pk H) (L : ExchangeLeaves F) :
    ExchangeFamily F.source :=
  fun i => exchangeChunk_of_collar_and_charts F i (L.side i) (L.faces i) (L.top i) (L.charts i)

theorem exchangeFamily_of_h56_carrier (F : H345.R4.Action Pk H) (L : ExchangeLeaves F)
    (i : ℕ) :
    ((exchangeFamily_of_h56 F L) i).triad.carrier =
      exchangedCarrier (B.core.raw.z i).carrier (F.removed i) (F.added i) := rfl

end Poincare4D.H67.R4
