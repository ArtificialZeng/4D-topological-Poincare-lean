import PrescribedBandMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CompactBandTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap RegularLevelSmoothTransport VariableRateSpeedTargets PrescribedBandTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Only original fields and actual compact subsets of their honest rooms.
Neither compact set nor either room is required nonempty. -/
structure CompactRooms (g : CappedCylinder (U:Set P)→ℝ) (lo hi : ℝ)
    (K0 K1 : Set (CappedCylinder (U:Set P)))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (O0 O1 : Set (CappedCylinder (U:Set P))) : Prop where
  smooth0 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X0 x⟩ : TangentBundle nativeModel _))
  smooth1 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X1 x⟩ : TangentBundle nativeModel _))
  compact0 : IsCompact K0
  compact1 : IsCompact K1
  subset0 : K0⊆O0
  subset1 : K1⊆O1
  open0 : IsOpen O0
  open1 : IsOpen O1
  disjoint : Disjoint O0 O1
  interior0 : ∀x∈O0,nativeModel.IsInteriorPoint x
  interior1 : ∀x∈O1,nativeModel.IsInteriorPoint x
  band0 : ∀x∈O0,g x∈Ioo lo hi
  band1 : ∀x∈O1,g x∈Ioo lo hi
  positive0 : ∀x∈O0,0<modelSpeed g X0 x
  positive1 : ∀x∈O1,0<modelSpeed g X1 x

/-- Whole-compact matching, using the unchanged old SlabField record. -/
structure CompactPlacement (g : CappedCylinder (U:Set P)→ℝ) (lo hi : ℝ)
    (K0 K1 : Set (CappedCylinder (U:Set P)))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (O0 O1 : Set (CappedCylinder (U:Set P))) where
  old : SlabField g lo hi
  new : SlabField g lo hi
  patch : Set (CappedCylinder (U:Set P))
  compactPatch : IsCompact patch
  subsetPatch : patch⊆O0∪O1
  unchanged : ∀x,x∉patch→new.V x=old.V x
  rateIdentity : ∀x,NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (new.V x))=
    NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (old.V x))
  endRoom : Set (CappedCylinder (U:Set P))
  openEnd : IsOpen endRoom
  containsEnds : range (bottom (U:Set P))∪range (top (U:Set P))⊆endRoom
  unchangedEnds : ∀x∈endRoom,new.V x=old.V x
  H0 : Set (CappedCylinder (U:Set P))
  H1 : Set (CappedCylinder (U:Set P))
  open0 : IsOpen H0
  open1 : IsOpen H1
  contains0 : K0⊆H0
  contains1 : K1⊆H1
  subset0 : H0⊆O0
  subset1 : H1⊆O1
  normalized0 : ∀x∈H0,new.V x=(modelSpeed g X0 x)⁻¹ • X0 x
  normalized1 : ∀x∈H1,new.V x=(modelSpeed g X1 x)⁻¹ • X1 x

def compactPrescribedBandFieldTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (lo hi : ℝ) (_ : lo<hi)
    (R : RegularBand U g lo hi) (K0 K1 : Set (CappedCylinder (U:Set P)))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (O0 O1 : Set (CappedCylinder (U:Set P)))
    (_ : CompactRooms g lo hi K0 K1 X0 X1 O0 O1),
    Nonempty (CompactPlacement g lo hi K0 K1 X0 X1 O0 O1)

def compactPrescribedRegularBandTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (lo hi : ℝ) (_ : lo<hi)
    (R : RegularBand U g lo hi) (K0 K1 : Set (CappedCylinder (U:Set P)))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (O0 O1 : Set (CappedCylinder (U:Set P)))
    (_ : CompactRooms g lo hi K0 K1 X0 X1 O0 O1),
    ∃ (A : CompactPlacement g lo hi K0 K1 X0 X1 O0 O1)
      (B : SmoothTransportFamily U g D₀.smooth lo hi R),B.dynamics.field=A.new.V

#print compactPrescribedBandFieldTarget
#print compactPrescribedRegularBandTarget
end Poincare4D.CompactBandTargets
