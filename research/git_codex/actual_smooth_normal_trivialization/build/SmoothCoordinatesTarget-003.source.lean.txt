import SmoothNormalFrameFinal
import SmoothLocalNormalLift

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalTrivialization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalFrameApproximation
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Real-linear coordinates of a literal quotient basis. -/
def basisCoordinate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) : V ≃ₗ[ℝ] ℂ :=
  b.repr.trans Complex.basisOneI.repr.symm

def basisForward {d : ℂ→X} {Ω : Opens ℂ}
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z)) :
    NormalTotal d (Ω : Set ℂ) → ↥(Ω : Set ℂ) × ℂ :=
  fun p=>(p.proj,basisCoordinate (b p.proj) p.2)

def basisInverse {d : ℂ→X} {Ω : Opens ℂ}
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z)) :
    ↥(Ω : Set ℂ) × ℂ → NormalTotal d (Ω : Set ℂ) :=
  fun p=>⟨p.1,(basisCoordinate (b p.1)).symm p.2⟩

/-- Smoothness in the EXISTING canonical quotient topology and derivative atlas. -/
def smoothBasisCoordinates {d : ℂ→X} (hd : ContMDiff IPlane JFour ∞ d)
    (Ω : Opens ℂ) (C : ∀ z : Ω,ImmersionChart d z)
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z)) : Prop :=
  letI : ChartedSpace ℂ (Ω : Set ℂ) := openRoomChartedSpace Ω
  letI := normalFiberBundle hd (Ω : Set ℂ) C
  letI := normalVectorBundle hd (Ω : Set ℂ) C
  letI := quotient_contMDiffVectorBundle hd Ω C
  ContMDiff (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ (basisForward b) ∧
    ContMDiff (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ (basisInverse b)

/-- Global real-linear forward/inverse coordinates, with their ACTUAL native basis. -/
structure SmoothNormalCoordinateData (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) where
  room : RegularRoom d S
  charts : ∀ z : room.omega,ImmersionChart d z
  frame : Fin 2 → ∀ z : ℂ,TangentSpace JFour (d z)
  frame_smooth : ∀ i,ContMDiffOn IPlane JFour.tangent ∞
    (fun z=>(⟨d z,frame i z⟩ : TangentBundle JFour X)) room.omega
  basis : ∀ z : room.omega,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z)
  basis_eq : ∀ z i,basis z i=(Submodule.Quotient.mk (frame i z) : DiskNormalQuotient d z)
  smooth : smoothBasisCoordinates hd room.omega charts basis

/-- CP1 raw original data; no smooth frame, atlas or trivialization input. -/
def actualSmoothNormalCoordinatesTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) [ContractibleSpace S]
    (_himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z∈S,JFour.IsInteriorPoint (d z)),
    Nonempty (SmoothNormalCoordinateData d hd S)

/-- CP2 retains the ORIGINAL u as first basis vector. Its existence remains a premise. -/
def actualPrescribedNormalCompletionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) [ContractibleSpace S]
    (_himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (u : ∀ z : ℂ,TangentSpace JFour (d z)) (O : Set ℂ) (_hO : IsOpen O) (_hSO : S⊆O)
    (_hu : ContMDiffOn IPlane JFour.tangent ∞ (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (_hnonzero : ∀ z∈S,(Submodule.Quotient.mk (u z) : DiskNormalQuotient d z)≠0),
    ∃ R : RegularRoom d S,(R.omega : Set ℂ)⊆O ∧
      (∀ z∈R.omega,(Submodule.Quotient.mk (u z) : DiskNormalQuotient d z)≠0) ∧
      ∃ w : ∀ z : ℂ,TangentSpace JFour (d z),
        ContMDiffOn IPlane JFour.tangent ∞ (fun z=>(⟨d z,w z⟩ : TangentBundle JFour X)) R.omega ∧
        ∀ z∈R.omega,∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
          b 0=(Submodule.Quotient.mk (u z) : DiskNormalQuotient d z) ∧
          b 1=(Submodule.Quotient.mk (w z) : DiskNormalQuotient d z)

end Poincare4D.ActualSmoothNormalTrivialization
