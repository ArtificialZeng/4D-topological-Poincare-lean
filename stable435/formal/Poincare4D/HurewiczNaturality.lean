/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the reference LICENSE.
Adapted from Topology/PiecewiseLinear/FirstHomologyCarrying.lean.
Only the chain-level naturality proof is reused; no PL closure is imported.
-/
import Poincare4D.HurewiczOneCompat
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexMaps

noncomputable section
set_option autoImplicit false
open CategoryTheory
namespace Poincare4D.CircleHomologyWinding.HurewiczCompat
open DifferentialGeometry.Topology
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
private noncomputable def integralOneCycleClass (c : integralSingularCycles 0 X) :
    integralSingularHomology 1 X :=
  (integralSingularHomologyCycleEquiv 0 X).symm (Submodule.Quotient.mk c)

private theorem mem_ker_sc_one_of_mem_integralSingularCycles (c : integralSingularCycles 0 X) :
    c.val ∈ LinearMap.ker ((integralSingularChains X).sc 1).g.hom := by
  change (integralSingularChains X).d 1 ((ComplexShape.down ℕ).next 1) c.val = 0
  rw [ChainComplex.next_nat_succ 0]
  exact c.property

private theorem integralOneCycleClass_eq_moduleHomologyClass (c : integralSingularCycles 0 X) :
    integralOneCycleClass c = moduleHomologyClass ((integralSingularChains X).sc 1)
      ⟨c.val, mem_ker_sc_one_of_mem_integralSingularCycles c⟩ := by
  apply (integralSingularHomologyCycleEquiv 0 X).injective
  rw [integralOneCycleClass, AddEquiv.apply_symm_apply]
  change _ = ((integralSingularChains X).sc' (0 + 2) (0 + 1) 0).moduleCatHomologyIso.hom
    (ShortComplex.homologyMap ((integralSingularChains X).isoSc' (0 + 2) (0 + 1) 0
      (by simp) (by simp)).hom (moduleHomologyClass _ _))
  rw [moduleHomologyClass_map, moduleHomologyClass_quotient]
  rfl

private theorem integralOneCycleClass_map (f : C(X, Y)) (c : integralSingularCycles 0 X)
    (d : integralSingularCycles 0 Y) (h : (integralSingularChainMap f).f 1 c.val = d.val) :
    integralSingularHomologyMap 1 f (integralOneCycleClass c) = integralOneCycleClass d := by
  rw [integralOneCycleClass_eq_moduleHomologyClass, integralOneCycleClass_eq_moduleHomologyClass]
  refine (moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 1).map
      (integralSingularChainMap f)) _).trans ?_
  congr 1
  exact Subtype.ext h

private theorem integralPathChain_map (f : C(X, Y)) {x y : X} (p : Path x y) :
    (integralSingularChainMap f).f 1 (integralPathChain p) =
      integralPathChain (p.map f.continuous) := by
  unfold integralPathChain
  rw [integralSimplexChain_map]
  congr 1

theorem integralLoopHomologyClass_map (f : C(X, Y)) {x : X} (p : Path x x) :
    integralSingularHomologyMap 1 f (integralLoopHomologyClass p) =
      integralLoopHomologyClass (p.map f.continuous) :=
  integralOneCycleClass_map f (integralLoopCycle p) (integralLoopCycle (p.map f.continuous))
    (integralPathChain_map f p)

theorem hurewiczOne_map (f : C(X, Y)) (x : X) (γ : FundamentalGroup X x) :
    (hurewiczOne (f x) (FundamentalGroup.map f x γ)).toAdd =
      integralSingularHomologyMap 1 f (hurewiczOne x γ).toAdd := by
  rcases γ with ⟨γ⟩
  induction γ using Path.Homotopic.Quotient.ind with
  | mk p =>
    change integralLoopHomologyClass (p.map f.continuous) =
      integralSingularHomologyMap 1 f (integralLoopHomologyClass p)
    exact (integralLoopHomologyClass_map f p).symm

theorem hurewiczOne_mapOfEq (f : C(X,Y)) {x : X} {y : Y} (h : f x=y)
    (γ : FundamentalGroup X x) :
    (hurewiczOne y (FundamentalGroup.mapOfEq f h γ)).toAdd=
      integralSingularHomologyMap 1 f (hurewiczOne x γ).toAdd := by
  subst y
  have hm : FundamentalGroup.mapOfEq f rfl γ=FundamentalGroup.map f x γ := by
    rw [FundamentalGroup.mapOfEq_apply]
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [hm]
  exact hurewiczOne_map f x γ

end Poincare4D.CircleHomologyWinding.HurewiczCompat
