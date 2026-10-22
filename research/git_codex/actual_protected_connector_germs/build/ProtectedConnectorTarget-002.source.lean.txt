import MonotoneConnectorMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProtectedConnectorTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets MonotoneConnectorTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Honest ORIGINAL fields and their placement/compatibility, not an
assembled field, desired germ certificate, or supplied flow. -/
structure OriginalEndpointGerms (g : CappedCylinder (U:Set P)→ℝ)
    (O : Set (CappedCylinder (U:Set P))) (a b eta : ℝ)
    (gamma : ℝ→CappedCylinder (U:Set P))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (U0 U1 : Set (CappedCylinder (U:Set P))) : Prop where
  smooth0 : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x=>(⟨x,X0 x⟩ : TangentBundle nativeModel _))
  smooth1 : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x=>(⟨x,X1 x⟩ : TangentBundle nativeModel _))
  open0 : IsOpen U0
  open1 : IsOpen U1
  subset0 : U0⊆O
  subset1 : U1⊆O
  disjoint : Disjoint U0 U1
  positive : 0<eta
  short : 2*eta<b-a
  contains0 : gamma '' Icc a (a+eta)⊆U0
  contains1 : gamma '' Icc (b-eta) b⊆U1
  negative0 : ∀ x∈U0,LT.lt (α:=ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (X0 x)) 0
  negative1 : ∀ x∈U1,LT.lt (α:=ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (X1 x)) 0
  agrees0 : ∀ t∈Icc a b,gamma t∈U0→X0 (gamma t)= -mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)
  agrees1 : ∀ t∈Icc a b,gamma t∈U1→X1 (gamma t)= -mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)

/-- OUTPUT actual compact smooth descending field retaining both original
germs on full open buffers; no off-curve unit normalization is required. -/
structure ProtectedField (g : CappedCylinder (U:Set P)→ℝ)
    (O : Set (CappedCylinder (U:Set P))) (a b eta : ℝ)
    (gamma : ℝ→CappedCylinder (U:Set P))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (U0 U1 : Set (CappedCylinder (U:Set P))) where
  V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x
  smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _))
  compact : IsCompact (tsupport V)
  support : tsupport V⊆O
  N : Set (CappedCylinder (U:Set P))
  openN : IsOpen N
  contains : gamma '' Icc a b⊆N
  subset : N⊆O
  negativeNative : ∀ x∈N,LT.lt (α:=ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) 0
  negativeFive : ∀ x∈N,dfV fiveModel g (toFiveField V) x<0
  along : ∀ t∈Icc a b,V (gamma t)= -mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)
  E0 : Set (CappedCylinder (U:Set P))
  open0 : IsOpen E0
  contains0 : gamma '' Icc a (a+eta)⊆E0
  subset0 : E0⊆U0
  germ0 : ∀ x∈E0,V x=X0 x
  E1 : Set (CappedCylinder (U:Set P))
  open1 : IsOpen E1
  contains1 : gamma '' Icc (b-eta) b⊆E1
  subset1 : E1⊆U1
  germ1 : ∀ x∈E1,V x=X1 x
  endOpen : Set (CappedCylinder (U:Set P))
  openEnd : IsOpen endOpen
  containsEnds : range (bottom (U:Set P))∪range (top (U:Set P))⊆endOpen
  zeroEnds : ∀ x∈endOpen,V x=0

structure CompleteProtectedFlow {O U0 U1 : Set (CappedCylinder (U:Set P))}
    {a b eta : ℝ} {gamma : ℝ→CappedCylinder (U:Set P)}
    {X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x}
    (A : ProtectedField g O a b eta gamma X0 X1 U0 U1) where
  flow : ℝ→CappedCylinder (U:Set P)→CappedCylinder (U:Set P)
  initial : ∀ x,flow 0 x=x
  integral : ∀ x,IsMIntegralCurve (fun t=>flow t x) A.V
  integralFive : ∀ x,IsMIntegralCurve (fun t=>flow t x) (toFiveField A.V)
  add : ∀ x s t,flow t (flow s x)=flow (s+t) x
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
    (fun z : ℝ×CappedCylinder (U:Set P)=>flow z.1 z.2)
  smoothFive : ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
    (fun z : ℝ×CappedCylinder (U:Set P)=>flow z.1 z.2)
  stationary : ∀ x,x∉tsupport A.V→∀ t,flow t x=x
  fixedEndOpen : ∀ x∈A.endOpen,∀ t,flow t x=x

structure ProtectedPassage {O U0 U1 : Set (CappedCylinder (U:Set P))}
    {a b eta : ℝ} {gamma : ℝ→CappedCylinder (U:Set P)}
    {X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x}
    (A : ProtectedField g O a b eta gamma X0 X1 U0 U1) (F : CompleteProtectedFlow A) : Prop where
  orbit : ∀ s∈Icc a b,∀ t∈Icc a b,F.flow (s-t) (gamma s)=gamma t
  whole : ∀ s∈Icc a b,∀ t∈Icc a b,∀ r∈uIcc 0 (s-t),
    s-r∈Icc a b ∧ F.flow r (gamma s)=gamma (s-r) ∧ g (F.flow r (gamma s))=s-r
  first : ∀ s∈Ioc a b,0<s-a ∧ F.flow (s-a) (gamma s)=gamma a ∧
    (∀ r∈Icc 0 (s-a),F.flow r (gamma s)∈gamma '' Icc a b) ∧
    (∀ r∈Ico 0 (s-a),a<g (F.flow r (gamma s)))

def actualProtectedConnectorFieldTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x)
    (a b delta : ℝ) (gamma : ℝ→CappedCylinder (U:Set P))
    (hArc : MonotoneArc g O a b delta gamma)
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (U0 U1 : Set (CappedCylinder (U:Set P))) (eta : ℝ)
    (hGerms : OriginalEndpointGerms g O a b eta gamma X0 X1 U0 U1),
    Nonempty (ProtectedField g O a b eta gamma X0 X1 U0 U1)

def actualProtectedConnectorTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x)
    (a b delta : ℝ) (gamma : ℝ→CappedCylinder (U:Set P))
    (hArc : MonotoneArc g O a b delta gamma)
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (U0 U1 : Set (CappedCylinder (U:Set P))) (eta : ℝ)
    (hGerms : OriginalEndpointGerms g O a b eta gamma X0 X1 U0 U1),
    ∃ (A : ProtectedField g O a b eta gamma X0 X1 U0 U1)
      (F : CompleteProtectedFlow A),ProtectedPassage A F

#print actualProtectedConnectorFieldTarget
#print actualProtectedConnectorTarget
end Poincare4D.ProtectedConnectorTargets
