import GFrameBoundaryObstructionTarget
import NormalBlockEquivalence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualGFrameBoundaryObstruction
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualNormalTransition ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming
open ActualOriginalSameCapBoundaryFrame ActualSmoothNormalQuotientBundle
open ActualSmoothNormalTrivialization ActualImmersedNormalThickening

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Coordinates built from the SAME G-free columns and their literal quotient
basis, smooth in the pre-existing native quotient topology. -/
def gFrameCoordinates (cap : ℂ → X) (hd : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P) :
    SmoothNormalCoordinateData cap hd disk := by
  let Ω : Opens ℂ := ⟨G.jets.free.Omega,G.jets.free.open_Omega⟩
  let R : RegularRoom cap disk :=
    ⟨Ω,G.jets.free.source_sub,G.jets.free.source_rank,G.jets.free.source_interior⟩
  let C := roomCharts hd R
  let b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient cap z) :=
    fun z => Classical.choose (G.jets.free.jets z z.property)
  have heq : ∀ (z : Ω) (i : Fin 2),
      b z i = (Submodule.Quotient.mk (G.jets.free.v i z) : DiskNormalQuotient cap z) :=
    fun z => (Classical.choose_spec (G.jets.free.jets z z.property)).1
  refine {
    room := R
    charts := C
    frame := G.jets.free.v
    frame_smooth := G.jets.free.frame_smooth
    basis := b
    basis_eq := heq
    smooth := ?_ }
  let _ : ChartedSpace ℂ (Ω : Set ℂ) := openRoomChartedSpace Ω
  apply smoothBasisCoordinates_of_sections Ω hd C b
  let _ := normalFiberBundle hd (Ω : Set ℂ) C
  let _ := normalVectorBundle hd (Ω : Set ℂ) C
  let _ := quotient_contMDiffVectorBundle hd Ω C
  intro i z
  have hsection : (fun y : (Ω : Set ℂ) => (⟨y,b y i⟩ : NormalTotal cap (Ω : Set ℂ))) =
      (fun y : (Ω : Set ℂ) => (⟨y,Submodule.Quotient.mk (G.jets.free.v i y)⟩ :
        NormalTotal cap (Ω : Set ℂ))) := by
    funext y
    rw [heq y i]
  rw [hsection]
  exact quotientSection_contMDiffAt hd Ω C (G.jets.free.v i)
    ((G.jets.free.frame_smooth i).contMDiffAt (G.jets.free.open_Omega.mem_nhds z.property))

theorem gFrameCoordinates_frame (cap : ℂ → X) (hd : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P) :
    (gFrameCoordinates cap hd P G).frame = G.jets.free.v := rfl

/-- The actual E derivative fixes the coordinates of every literal G column;
this identifies the global G-coordinate restriction on the SAME quotient. -/
theorem gFrameCoordinates_boundary_reading
    (cap : ℂ → X) (hd : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (hfree : G.jets.free.H = G.H)
    (E : ∀ u : Circle, (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (cap (u:ℂ)))
    (hactual : ∀ u : Circle, (E u).toContinuousLinearMap =
      mfderiv (IPlane.prod IPlane) JFour G.H ((u:ℂ),0))
    (horizontal : ∀ (u : Circle) (z : ℂ), E u (z,0)=mfderiv IPlane JFour cap (u:ℂ) z)
    (u : Circle) (q : DiskNormalQuotient cap (u:ℂ)) :
    (diskTrivialization (gFrameCoordinates cap hd P G)
      ⟨boundaryBase (Homeomorph.refl disk) u,q⟩).2 =
    trueNormalQuotientEquiv (V := EuclideanSpace ℝ (Fin 4))
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
      (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from E u) (horizontal u) q := by
  let B := gFrameCoordinates cap hd P G
  let z : disk := boundaryBase (Homeomorph.refl disk) u
  let b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient cap (u:ℂ)) :=
    B.basis (diskInclusion B z)
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour cap (u:ℂ)
  let F : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := E u
  have hF : ∀ v : ℂ, F (v,0)=A v := horizontal u
  have hu : (u:ℂ)∈G.jets.free.Omega :=
    G.jets.free.source_sub (sphere_subset_closedBall u.property)
  obtain ⟨_b,_hb,L,hL,_hLhorizontal,hLvertical⟩ := G.jets.free.jets (u:ℂ) hu
  have hMap := congrArg (fun H : ℂ × ℂ → X =>
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour H ((u:ℂ),0))) hfree
  have hFL : F.toContinuousLinearMap = L.toContinuousLinearMap :=
    (hactual u).trans (hMap.symm.trans hL)
  have hcolumn : ∀ i : Fin 2, F (0,Complex.basisOneI i)=G.jets.free.v i (u:ℂ) := by
    intro i
    exact ((congrArg (fun D : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
      D (0,Complex.basisOneI i)) hFL).trans (hLvertical (Complex.basisOneI i))).trans
        (frameColumn_apply_basis (fun j => G.jets.free.v j (u:ℂ)) i)
  have hb : ∀ i : Fin 2,
      b i = (Submodule.Quotient.mk (G.jets.free.v i (u:ℂ)) : DiskNormalQuotient cap (u:ℂ)) := by
    intro i
    exact B.basis_eq (diskInclusion B z) i
  have hc : (basisCoordinate b).toLinearMap =
      (trueNormalQuotientEquiv (V := EuclideanSpace ℝ (Fin 4)) A F hF).toLinearMap := by
    apply b.ext
    intro i
    change basisCoordinate b (b i) = trueNormalQuotientEquiv
      (V := EuclideanSpace ℝ (Fin 4)) A F hF (b i)
    rw [basisCoordinate_basis,hb i,←hcolumn i]
    change Complex.basisOneI i = (F.symm (F (0,Complex.basisOneI i))).2
    rw [F.symm_apply_apply]
  exact congrArg (fun D => D q) hc

end Poincare4D.ActualGFrameBoundaryObstruction
#print axioms Poincare4D.ActualGFrameBoundaryObstruction.gFrameCoordinates_boundary_reading
