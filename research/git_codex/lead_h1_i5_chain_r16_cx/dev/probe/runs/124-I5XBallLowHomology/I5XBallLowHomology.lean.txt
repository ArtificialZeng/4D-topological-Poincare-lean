import I5XAdjunctionHomology
import I5XFundamentalGroupTools
import I4XLocalCoreHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace Metric
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology

def puncturedOpenBallHomeo (E : Type) [NormedAddCommGroup E] :
    (puncturedOpenBallInBall E : Set (ball (0 : E) 1)) ≃ₜ ↥(ball (0 : E) 1 \ {0}) where
  toFun z := ⟨z.val.val, z.val.property, z.property⟩
  invFun z := ⟨⟨z.val, z.property.1⟩, z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem puncturedOpenBall_relativeH1 :
    Subsingleton (integralRelativeHomology 1 (puncturedOpenBallInBall (Disk 2))) := by
  let E := Disk 2
  obtain ⟨e⟩ := I5C.puncturedBall_homotopyEquiv_sphere E
  let : PathConnectedSpace (sphere (0 : E) 1) := inferInstanceAs (PathConnectedSpace CircleSource)
  let : PathConnectedSpace (puncturedOpenBallInBall E) :=
    pathConnectedSpace_of_homotopyEquiv ((puncturedOpenBallHomeo E).toHomotopyEquiv.trans e)
  let : ContractibleSpace (ball (0 : E) 1) :=
    (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  exact I4X.relativeH1_of_contractible_connected_base _ _

theorem puncturedOpenBall_relativeH2 :
    Subsingleton (integralRelativeHomology 2 (puncturedOpenBallInBall (CD 2))) := by
  let E := CD 2
  let A := puncturedOpenBallInBall E
  let : ContractibleSpace (ball (0 : E) 1) :=
    (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  obtain ⟨e⟩ := I5C.puncturedBall_homotopyEquiv_sphere E
  let e' := ((puncturedOpenBallHomeo E).toHomotopyEquiv.trans e).trans I5C.cd2SphereHomeo.toHomotopyEquiv
  have hs : Subsingleton (integralSingularHomology 1 SphereTwo) :=
    integralSphereHomology_subsingleton 2 1 (EuclideanSpace ℝ (Fin 3)) (by simp) (by decide) (by decide)
  have hA : Subsingleton (integralSingularHomology 1 A) := by
    let := hs
    exact (integralSingularHomologyHomotopyEquiv 1 e').injective.subsingleton
  have hX := integralSingularHomology_subsingleton_of_contractible 2 (by decide) (ball (0 : E) 1)
  have hz (x : integralRelativeHomology 2 A) : x = 0 := by
    obtain ⟨a, ha⟩ := (integralRelative_exact_relative 1 A x).mp (hA.allEq _ 0)
    rw [hX.allEq a 0, map_zero] at ha
    exact ha.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Poincare4D.H1.Handle.I5X
