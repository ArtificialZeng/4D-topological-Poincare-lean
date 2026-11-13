import InstanceNoHandles
import Mathlib.LinearAlgebra.Determinant

/-! The explicit middle of a standard cancelling pair. The five-dimensional
attaching quotients and their homology comparison are still to be constructed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR3.OnePair
open DifferentialGeometry.Topology CompactTriadInterface
abbrev S := Sphere2
abbrev V := EuclideanSpace ℝ (Fin 2)
abbrev M := S × S
abbrev J := (𝓡 2).prod (𝓡 2)
def p : S := ⟨EuclideanSpace.single 0 (1 : ℝ), by
  simp [EuclideanSpace.single,PiLp.norm_single]⟩
def ascending : C(S,M) := ⟨fun s => (s,p),by fun_prop⟩
def descending : C(S,M) := ⟨fun s => (p,s),by fun_prop⟩
theorem ascending_smooth : ContMDiff (𝓡 2) J ∞ ascending :=
  contMDiff_id.prodMk contMDiff_const
theorem descending_smooth : ContMDiff (𝓡 2) J ∞ descending :=
  contMDiff_const.prodMk contMDiff_id
theorem ascending_embedding : IsClosedEmbedding ascending :=
  ascending.continuous.isClosedEmbedding (by intro a b h; exact congrArg Prod.fst h)
theorem descending_embedding : IsClosedEmbedding descending :=
  descending.continuous.isClosedEmbedding (by intro a b h; exact congrArg Prod.snd h)
theorem unique_intersection (a d : S) : ascending a = descending d ↔ a = p ∧ d = p := by
  constructor
  · intro h; exact ⟨congrArg Prod.fst h,(congrArg Prod.snd h).symm⟩
  · rintro ⟨rfl,rfl⟩; rfl

/-- Actual sheet derivatives expressed in their shared product model frame. -/
def ascendingD : V →L[ℝ] (V × V) :=
  (tangentSpaceCastModel (I := J) (ascending p)).toContinuousLinearMap.comp
    ((mfderiv (𝓡 2) J ascending p).comp
      (tangentSpaceCastModel (I := 𝓡 2) p).symm.toContinuousLinearMap)
def descendingD : V →L[ℝ] (V × V) :=
  (tangentSpaceCastModel (I := J) (descending p)).toContinuousLinearMap.comp
    ((mfderiv (𝓡 2) J descending p).comp
      (tangentSpaceCastModel (I := 𝓡 2) p).symm.toContinuousLinearMap)

theorem ascending_derivative (v : V) : ascendingD v = (v,0) := by
  simp [ascendingD,ascending,mfderiv_prod_left,tangentSpaceCastModel]
  rfl
theorem descending_derivative (v : V) : descendingD v = (0,v) := by
  simp [descendingD,descending,mfderiv_prod_right,tangentSpaceCastModel]
  rfl

def tangent : (V × V) →L[ℝ] (V × V) :=
  ascendingD.comp (ContinuousLinearMap.fst ℝ V V) +
    descendingD.comp (ContinuousLinearMap.snd ℝ V V)

theorem tangent_identity : tangent = ContinuousLinearMap.id ℝ (V × V) := by
  apply ContinuousLinearMap.ext
  intro v
  change ascendingD v.1 + descendingD v.2 = v
  rw [ascending_derivative,descending_derivative]
  simp

def orientedIncidence : ℤ :=
  if 0 < LinearMap.det tangent.toLinearMap then 1
  else if LinearMap.det tangent.toLinearMap < 0 then -1 else 0

theorem orientedIncidence_one : orientedIncidence = 1 := by
  simp [orientedIncidence,tangent_identity]

end Poincare4D.TriadContractR3.OnePair
