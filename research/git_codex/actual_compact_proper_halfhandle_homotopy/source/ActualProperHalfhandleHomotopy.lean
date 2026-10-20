import ActualCompactHalfhandleSupport
import CompactlySupportedHomotopyProper

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualCompactProperHalfhandleHomotopy
open ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
variable {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
  {x | bottom (U:Set P) x ∈ retainedSet R m}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
  {x | top (U:Set P) x ∈ retainedSet R m}}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}

variable (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)


/-- ACTUAL uniform compact-preimage control on the SAME noncompact enlarged
tail. DS149's generic result is specialized using the internally constructed
actual K and its genuine pointwise fixing law. -/
theorem actualCollapse_isCompact_preimage (C : Set (Enlarged F)) (hC : IsCompact C) :
    IsCompact ((actualCollapse F) ⁻¹' C) :=
  CompactlySupportedHomotopyProper.supported_homotopy_isCompact_preimage
    (actualCollapse F).continuous (actualSupport_compact F)
    (actualCollapse_eq_self_outside F) C hC

/-- Genuine properness of the ENTIRE jointly continuous I×Aplus→Aplus map.
Actual compact coherence is derived internally, never supplied as a final
hypothesis on the original geometric construction. -/
theorem actualCollapse_isProperMap : IsProperMap (actualCollapse F) := by
  let _ : CompactlyCoherentSpace (Enlarged F) := actual_enlarged_compactlyCoherentSpace F
  exact CompactlySupportedHomotopyProper.supported_homotopy_isProperMap
    (actualCollapse F).continuous (actualSupport_compact F)
    (actualCollapse_eq_self_outside F)

/-- Every actual fixed-time collapse is proper on SAME Aplus with the SAME
actual compact support. This includes the genuine time-one collapse map. -/
theorem actualCollapse_fixedTime_isProperMap (u : I) :
    IsProperMap (fun y : Enlarged F => actualCollapse F (u,y)) := by
  let _ : CompactlyCoherentSpace (Enlarged F) := actual_enlarged_compactlyCoherentSpace F
  exact CompactlySupportedHomotopyProper.supported_homotopy_fixedTime_isProperMap
    (actualCollapse F).continuous (actualSupport_compact F)
    (actualCollapse_eq_self_outside F) u

/-- The SAME ACTUAL relative strong deformation now has genuine uniform
proper control. K is internally constructed from ALL actual whole branches;
no compactness of Aold, desired support, map or properness input is assumed.
The relative core is exactly DS146's old tail plus actual physical traces,
not the whole ambient W. -/
theorem exists_actual_compact_proper_relative_collapse :
    ∃ K : Set (Enlarged F), IsCompact K ∧
      (∀ (u : I) (y : Enlarged F), y ∉ K → actualCollapse F (u,y) = y) ∧
      (∀ u : I, MapsTo (fun y : Enlarged F => actualCollapse F (u,y)) K K) ∧
      IsProperMap (actualCollapse F) ∧
      (∀ C : Set (Enlarged F), IsCompact C → IsCompact ((actualCollapse F) ⁻¹' C)) ∧
      (∀ u : I, IsProperMap (fun y : Enlarged F => actualCollapse F (u,y))) ∧
      (∀ (u : I) (y : Enlarged F), y ∈ RelativeCore F → actualCollapse F (u,y) = y) ∧
      (∀ y : Enlarged F, actualCollapse F (0,y) = y) ∧
      (∀ y : Enlarged F, actualCollapse F (1,y) ∈ RelativeCore F) :=
  ⟨actualSupport F,actualSupport_compact F,actualCollapse_eq_self_outside F,
    actualCollapse_maps_support F,actualCollapse_isProperMap F,
    actualCollapse_isCompact_preimage F,actualCollapse_fixedTime_isProperMap F,
    fun u y hy => actualCollapse_core_fixed F u hy,
    actualCollapse_start F,actualCollapse_finish F⟩

end Poincare4D.ActualCompactProperHalfhandleHomotopy
