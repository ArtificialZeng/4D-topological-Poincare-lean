import ColevelInclusionDiagram
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Topology TopologicalSpace
open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelCellPairExcision
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "COMPONENT_GENERIC_CONGR_BEGIN"
  out.flush

set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem relativeMap_value_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) {A : Set X} {B : Set Y} {f g : C(X,Y)}
    (hf : MapsTo f A B) (hg : MapsTo g A B) (hfg : f=g)
    (x : integralRelativeHomology n A) :
    integralRelativeHomologyMap n f (A:=A) (B:=B) hf x=
      integralRelativeHomologyMap n g (A:=A) (B:=B) hg x := by
  subst g
  rfl


run_cmd do
  let out ← IO.getStdout
  out.putStrLn "COMPONENT_GENERIC_CONGR_DONE"
  out.flush

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
  (T : CutFamily F c ε) (hg : Continuous g) (S : Set T.adjunction)
  (hpull : ∀j : Index F c,∀q : cellSpace F c j,
    cellIntoAdjunction T j q∈S ↔ q∈cellCollarSet F c j)

/- Exact pullback of the new base under the literal component homeomorphism. -/
include hpull in
theorem interiorComponent_maps (j : Index F c) :
    MapsTo (cellInteriorHomeomorph T hg j)
      (subspaceIntersection (cellCollarSet F c j) (cellInterior F c j))
      {y : openCellImage T j | y.val∈S} := by
  intro q hq
  change (cellInteriorHomeomorph T hg j q).val∈S
  rw [cellInteriorHomeomorph_point]
  exact (hpull j q.val).mpr hq


run_cmd do
  let out ← IO.getStdout
  out.putStrLn "COMPONENT_MAPS_DONE"
  out.flush

include hpull in
theorem interiorComponent_symm_maps (j : Index F c) :
    MapsTo (cellInteriorHomeomorph T hg j).symm
      {y : openCellImage T j | y.val∈S}
      (subspaceIntersection (cellCollarSet F c j) (cellInterior F c j)) := by
  intro y hy
  apply (hpull j ((cellInteriorHomeomorph T hg j).symm y).val).mp
  have hpoint : cellIntoAdjunction T j ((cellInteriorHomeomorph T hg j).symm y).val=y.val :=
    (cellInteriorHomeomorph_point T hg j _).symm.trans
      (congrArg (fun z : openCellImage T j => z.val)
        ((cellInteriorHomeomorph T hg j).apply_symm_apply y))
  rw [hpoint]
  exact hy


run_cmd do
  let out ← IO.getStdout
  out.putStrLn "COMPONENT_SYMM_DONE"
  out.flush

def interiorComponentMap (n : ℕ) (j : Index F c) :
    integralRelativeHomology n (subspaceIntersection (cellCollarSet F c j) (cellInterior F c j)) →ₗ[ℤ]
      integralRelativeHomology n {y : openCellImage T j | y.val∈S} :=
  integralRelativeHomologyMap n
    ⟨cellInteriorHomeomorph T hg j,(cellInteriorHomeomorph T hg j).continuous⟩
    (interiorComponent_maps T hg S hpull j)


run_cmd do
  let out ← IO.getStdout
  out.putStrLn "COMPONENT_MAP_DEF_DONE"
  out.flush

theorem interiorComponentMap_bijective (n : ℕ) (j : Index F c) :
    Function.Bijective (interiorComponentMap T hg S hpull n j) := by
  let e := integralRelativeHomologyHomeomorphIso n (cellInteriorHomeomorph T hg j)
    (subspaceIntersection (cellCollarSet F c j) (cellInterior F c j))
    {y : openCellImage T j | y.val∈S}
    (interiorComponent_maps T hg S hpull j) (interiorComponent_symm_maps T hg S hpull j)
  change Function.Bijective e.hom
  exact (ConcreteCategory.isIso_iff_bijective e.hom).mp (by infer_instance)


run_cmd do
  let out ← IO.getStdout
  out.putStrLn "COMPONENT_MAP_BIJECTIVE_DONE"
  out.flush

include hpull in
omit [T2Space P] in
theorem cellCollarIntoBase_maps (j : Index F c) :
    MapsTo (cellIntoAdjunction T j) (cellCollarSet F c j) S :=
  fun q hq => (hpull j q).mpr hq


run_cmd do
  let out ← IO.getStdout
  out.putStrLn "COMPONENT_BASE_MAPS_DONE"
  out.flush

/- Exact naturality square of the two actual interior inclusions. -/
set_option maxHeartbeats 300000 in
theorem interiorComponent_square (n : ℕ) (j : Index F c)
    (z : integralRelativeHomology n (subspaceIntersection (cellCollarSet F c j) (cellInterior F c j))) :
    integralRelativeHomologyMap n (disjointPairInclusion (openCellImage T) j)
      (disjointPairInclusion_maps (openCellImage T) S j)
      (interiorComponentMap T hg S hpull n j z)=
    integralRelativeHomologyMap n (cellIntoAdjunction T j) (cellCollarIntoBase_maps T S hpull j)
      (integralRelativeHomologyMap n (singularSubspaceInclusion (cellInterior F c j))
        (subspaceIntersection_mapsTo (cellCollarSet F c j) (cellInterior F c j)) z) := by
  let e : C(cellInterior F c j,openCellImage T j) :=
    ⟨cellInteriorHomeomorph T hg j,(cellInteriorHomeomorph T hg j).continuous⟩
  have hfn : (disjointPairInclusion (openCellImage T) j).comp e=
      (cellIntoAdjunction T j).comp (singularSubspaceInclusion (cellInterior F c j)) := by
    apply ContinuousMap.ext
    exact cellInteriorHomeomorph_point T hg j
  have hl := integralRelativeHomologyMap_comp n e (disjointPairInclusion (openCellImage T) j)
    (interiorComponent_maps T hg S hpull j) (disjointPairInclusion_maps (openCellImage T) S j)
  have hr := integralRelativeHomologyMap_comp n (singularSubspaceInclusion (cellInterior F c j))
    (cellIntoAdjunction T j) (subspaceIntersection_mapsTo (cellCollarSet F c j) (cellInterior F c j))
    (cellCollarIntoBase_maps T S hpull j)
  calc
    _=integralRelativeHomologyMap n ((disjointPairInclusion (openCellImage T) j).comp e)
      ((disjointPairInclusion_maps (openCellImage T) S j).comp
        (interiorComponent_maps T hg S hpull j)) z := (LinearMap.congr_fun hl z).symm
    _=integralRelativeHomologyMap n ((cellIntoAdjunction T j).comp
      (singularSubspaceInclusion (cellInterior F c j)))
      ((cellCollarIntoBase_maps T S hpull j).comp
        (subspaceIntersection_mapsTo (cellCollarSet F c j) (cellInterior F c j))) z := by
      exact relativeMap_value_congr n
        (A:=subspaceIntersection (cellCollarSet F c j) (cellInterior F c j)) (B:=S)
        (f:=(disjointPairInclusion (openCellImage T) j).comp e)
        (g:=(cellIntoAdjunction T j).comp (singularSubspaceInclusion (cellInterior F c j)))
        ((disjointPairInclusion_maps (openCellImage T) S j).comp
          (interiorComponent_maps T hg S hpull j))
        ((cellCollarIntoBase_maps T S hpull j).comp
          (subspaceIntersection_mapsTo (cellCollarSet F c j) (cellInterior F c j))) hfn z
    _=_ := LinearMap.congr_fun hr z


run_cmd do
  let out ← IO.getStdout
  out.putStrLn "COMPONENT_SQUARE_DONE"
  out.flush

/- Local transfer is made from the actual identity-base expansion, inverse of
actual open excision, and the original image homeomorphism, in that order. -/
def cellLocalTransfer (n : ℕ) (j : Index F c) :
    integralRelativeHomology n (cellFace F c j) →ₗ[ℤ]
      integralRelativeHomology n {y : openCellImage T j | y.val∈S} :=
  (interiorComponentMap T hg S hpull n j).comp
    ((LinearEquiv.ofBijective
      (integralRelativeHomologyMap n (singularSubspaceInclusion (cellInterior F c j))
        (subspaceIntersection_mapsTo (cellCollarSet F c j) (cellInterior F c j)))
      (cellInterior_excision_bijective F c j n)).symm.toLinearMap.comp
      (integralRelativeHomologyMap n (ContinuousMap.id (cellSpace F c j))
        (show MapsTo (ContinuousMap.id (cellSpace F c j)) (cellFace F c j) (cellCollarSet F c j)
          from fun _ h => cellFace_subset_collar F c j h)))


run_cmd do
  let out ← IO.getStdout
  out.putStrLn "COMPONENT_TRANSFER_DEFINED"
  out.flush

theorem cellLocalTransfer_bijective (n : ℕ) (j : Index F c) :
    Function.Bijective (cellLocalTransfer T hg S hpull n j) := by
  exact (interiorComponentMap_bijective T hg S hpull n j).comp
    ((LinearEquiv.ofBijective
      (integralRelativeHomologyMap n (singularSubspaceInclusion (cellInterior F c j))
        (subspaceIntersection_mapsTo (cellCollarSet F c j) (cellInterior F c j)))
      (cellInterior_excision_bijective F c j n)).symm.bijective.comp
      (cellFace_to_collar_bijective F c j n))


run_cmd do
  let out ← IO.getStdout
  out.putStrLn "COMPONENT_TRANSFER_BIJECTIVE"
  out.flush

set_option maxHeartbeats 300000 in
theorem cellLocalTransfer_square (n : ℕ) (j : Index F c)
    (x : integralRelativeHomology n (cellFace F c j)) :
    integralRelativeHomologyMap n (disjointPairInclusion (openCellImage T) j)
      (disjointPairInclusion_maps (openCellImage T) S j) (cellLocalTransfer T hg S hpull n j x)=
    integralRelativeHomologyMap n (cellIntoAdjunction T j) (cellCollarIntoBase_maps T S hpull j)
      (integralRelativeHomologyMap n (ContinuousMap.id (cellSpace F c j))
        (show MapsTo (ContinuousMap.id (cellSpace F c j)) (cellFace F c j) (cellCollarSet F c j)
          from fun _ h => cellFace_subset_collar F c j h) x) := by
  let e := LinearEquiv.ofBijective
    (integralRelativeHomologyMap n (singularSubspaceInclusion (cellInterior F c j))
      (subspaceIntersection_mapsTo (cellCollarSet F c j) (cellInterior F c j)))
    (cellInterior_excision_bijective F c j n)
  have h := interiorComponent_square T hg S hpull n j
    (e.symm (integralRelativeHomologyMap n (ContinuousMap.id (cellSpace F c j))
      (show MapsTo (ContinuousMap.id (cellSpace F c j)) (cellFace F c j) (cellCollarSet F c j)
        from fun _ h => cellFace_subset_collar F c j h) x))
  have heval : integralRelativeHomologyMap n
      (singularSubspaceInclusion (cellInterior F c j))
      (subspaceIntersection_mapsTo (cellCollarSet F c j) (cellInterior F c j))
      (e.symm (integralRelativeHomologyMap n (ContinuousMap.id (cellSpace F c j))
        (show MapsTo (ContinuousMap.id (cellSpace F c j)) (cellFace F c j) (cellCollarSet F c j)
          from fun _ h => cellFace_subset_collar F c j h) x))=
      integralRelativeHomologyMap n (ContinuousMap.id (cellSpace F c j))
        (show MapsTo (ContinuousMap.id (cellSpace F c j)) (cellFace F c j) (cellCollarSet F c j)
          from fun _ h => cellFace_subset_collar F c j h) x := e.apply_symm_apply _
  exact h.trans (congrArg (fun y => integralRelativeHomologyMap n (cellIntoAdjunction T j)
    (cellCollarIntoBase_maps T S hpull j) y) heval)

#print axioms interiorComponentMap_bijective
#print axioms cellLocalTransfer_bijective
#print axioms cellLocalTransfer_square
end Poincare4D.ActualColevelCellPairExcision
