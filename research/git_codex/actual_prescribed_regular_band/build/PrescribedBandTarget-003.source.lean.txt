import VariableRateSpeedConsumers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.PrescribedBandTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap RegularLevelSmoothTransport VariableRateSpeedTargets
open NativeFlow NativeBoundaryFlow
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Raw local original fields and placement of their marked points only.
No band field, flow, collinearity or successful connector is input. -/
structure OriginalRooms (g : CappedCylinder (U:Set P)→ℝ)
    (lo hi : ℝ) (y0 y1 : CappedCylinder (U:Set P))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (O0 O1 : Set (CappedCylinder (U:Set P))) : Prop where
  smooth0 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X0 x⟩ : TangentBundle nativeModel _))
  smooth1 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X1 x⟩ : TangentBundle nativeModel _))
  open0 : IsOpen O0
  open1 : IsOpen O1
  contains0 : y0∈O0
  contains1 : y1∈O1
  disjoint : Disjoint O0 O1
  interior0 : ∀x∈O0,nativeModel.IsInteriorPoint x
  interior1 : ∀x∈O1,nativeModel.IsInteriorPoint x
  band0 : ∀x∈O0,g x∈Ioo lo hi
  band1 : ∀x∈O1,g x∈Ioo lo hi
  positive0 : ∀x∈O0,0<modelSpeed g X0 x
  positive1 : ∀x∈O1,0<modelSpeed g X1 x

/-- Pointwise native field laws, retained before completing any flow. -/
structure SlabField (g : CappedCylinder (U:Set P)→ℝ) (lo hi : ℝ) where
  V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x
  smooth : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _))
  compact : IsCompact (tsupport V)
  rate : ∀x,g x∈Icc lo hi→(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x) : ℝ)= -1
  bounds : ∀x,LE.le (α:=ℝ) (-1) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) ∧ LE.le (α:=ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) 0
  tangent : TangentToEnds U V

/-- Actual compact interior modification with full normalized original germs. -/
structure PrescribedField (g : CappedCylinder (U:Set P)→ℝ) (lo hi : ℝ)
    (y0 y1 : CappedCylinder (U:Set P))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (O0 O1 : Set (CappedCylinder (U:Set P))) where
  old : SlabField g lo hi
  new : SlabField g lo hi
  K : Set (CappedCylinder (U:Set P))
  compactK : IsCompact K
  subsetK : K⊆O0∪O1
  unchanged : ∀x,x∉K→new.V x=old.V x
  endRoom : Set (CappedCylinder (U:Set P))
  openEnd : IsOpen endRoom
  containsEnds : range (bottom (U:Set P))∪range (top (U:Set P))⊆endRoom
  unchangedEnds : ∀x∈endRoom,new.V x=old.V x
  H0 : Set (CappedCylinder (U:Set P))
  H1 : Set (CappedCylinder (U:Set P))
  open0 : IsOpen H0
  open1 : IsOpen H1
  contains0 : y0∈H0
  contains1 : y1∈H1
  subset0 : H0⊆O0
  subset1 : H1⊆O1
  normalized0 : ∀x∈H0,new.V x=(modelSpeed g X0 x)⁻¹ • X0 x
  normalized1 : ∀x∈H1,new.V x=(modelSpeed g X1 x)⁻¹ • X1 x

def actualPrescribedBandFieldTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (lo hi : ℝ) (_ : lo<hi)
    (R : RegularBand U g lo hi) (y0 y1 : CappedCylinder (U:Set P))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (O0 O1 : Set (CappedCylinder (U:Set P)))
    (_ : OriginalRooms g lo hi y0 y1 X0 X1 O0 O1),
    Nonempty (PrescribedField g lo hi y0 y1 X0 X1 O0 O1)

def actualPrescribedRegularBandTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (lo hi : ℝ) (_ : lo<hi)
    (R : RegularBand U g lo hi) (a b : ℝ) (y0 y1 : CappedCylinder (U:Set P))
    (_ : g y0=a) (_ : g y1=b)
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (O0 O1 : Set (CappedCylinder (U:Set P)))
    (_ : OriginalRooms g lo hi y0 y1 X0 X1 O0 O1),
    ∃ (A : PrescribedField g lo hi y0 y1 X0 X1 O0 O1)
      (B : SmoothTransportFamily U g D₀.smooth lo hi R)
      (c : ℝ) (x0 x1 : CappedCylinder (U:Set P)),
      B.dynamics.field=A.new.V ∧ c∈Ioo lo hi ∧
      x0=B.dynamics.flow y0 (a-c) ∧ x1=B.dynamics.flow y1 (b-c) ∧
      g x0=c ∧ g x1=c ∧
      B.dynamics.flow x0 (c-a)=y0 ∧ B.dynamics.flow x1 (c-b)=y1 ∧
      RatePlacement B.dynamics a b c x0 x1 X0 X1 A.H0 A.H1

#print actualPrescribedBandFieldTarget
#print actualPrescribedRegularBandTarget
end Poincare4D.PrescribedBandTargets
