import I4SStage2Reduction
import I4SBandPersistence
import I4SSiteKill

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C I5X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A sufficient geometric statement for the source-band interior route.
Each selected member of the old spanning set is represented by an actual
filling in the fixed source band, with its full boundary on the frontier. -/
def I4Stage2SourceBandGeneratorDisk (R : OriginalRealization U) : Prop :=
  ∀ (m n b₁ b₂ : ℕ), 0 < n → b₁ ≤ b₂ →
    ∀ (X : Set (W U)) (_N : NeatFrontier U X), IsClosed X →
      X ⊆ {x | R.inputs.level m < R.function x} → InvUpTo 3 n X →
      ComponentsMeetFrontier U (minusSide n) X → FrontierComponentsMeetSide U (minusSide n) X →
      frontier X ⊆ band R m b₁ → originalTail R b₁ ⊆ X →
      I4ArchFree (minusSide n) X →
      BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) X →
      ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)) →
      ∀ s : Finset (integralRelativeHomology 2 (minusBoundary n X)), s.Nonempty →
        Submodule.span ℤ (s : Set (integralRelativeHomology 2 (minusBoundary n X))) = ⊤ →
        ∃ g ∈ s, ∃ f : C(UnitDisk,X),
          (∀ z, (f z).val ∈ band R m b₁ ∩ interiorStratum U) ∧
          ∃ hf : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f z).val ∈ frontier X,
            ∃ c : integralRelativeHomology 2 unitDiskBoundary,
              integralRelativeHomologyMap 2 f
                (show MapsTo f unitDiskBoundary (minusBoundary n X) from fun z hz => Or.inl (hf z hz)) c = g

/-- Keeping the support inside the source band makes the band return
automatic. The representative-disk clause is the only input of this route. -/
theorem controlled_generator_step_of_source_band_disk (R : OriginalRealization U)
    (hDisk : I4Stage2SourceBandGeneratorDisk R) : I4Stage2ControlledGeneratorStep R := by
  intro m n b₂ hn X N hX hAbove hInv hMeet hF hState hNonzero s hs hspan
  obtain ⟨b₁,hbb,hFr,hDeep,hAF,hPi⟩ := hState
  obtain ⟨g,hgs,f,hfO,hfF,c,hgc⟩ :=
    hDisk m n b₁ b₂ hn hbb X N hX hAbove hInv hMeet hF hFr hDeep hAF hPi hNonzero s hs hspan
  have hK := isCompact_compactCompl_of_deep R (h := b₁) hDeep
  let O := band R m b₁ ∩ interiorStratum U
  have hO : IsOpen O := (I4C.isOpen_band R m b₁).inter I5X.isOpen_interiorStratum
  obtain ⟨S,hk,hp,V,hV,hSV,hVcl,hKill⟩ :=
    single_interior_site_kills_filling_class R n N hX hK hO inter_subset_right f hfO hfF c
  have hV₁ : closure V ⊆ band R m b₁ := hVcl.trans inter_subset_left
  have hV₂ : closure V ⊆ band R m b₂ := hV₁.trans hPi.1
  have hVI : closure V ⊆ interiorStratum U := hVcl.trans inter_subset_right
  refine ⟨g,hgs,S,hk,hp,V,hV,hSV,fun _ hx => ⟨hV₂ hx,hVI hx⟩,?_⟩
  intro Res
  obtain ⟨hFr',hDeep'⟩ := single_subtract_retains_band_data R hV₁ Res hFr hDeep
  have hAF' := archFree_of_single_interior_two N hp hk hVI Res hAF
  have hPi' := bandRelPi1From_after_single_interior N (I4C.isOpen_band R m b₂)
    (hFr.trans hPi.1) hPi hp hV₂ (subset_closure.trans hVI) Res
  refine ⟨?_,⟨b₁,hbb,hFr',hDeep',hAF',hPi'⟩⟩
  rw [← hgc]
  exact hKill Res

end Poincare4D.H1.Handle.I4S
