import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy
import Mathlib.Topology.ContinuousMap.Sigma

/-! Based loop-map triviality, including free homotopy invariance and actual
Sigma components. This is a property of maps, not a generation assumption. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AdjunctionGroupGeneration
open Set Topology ContinuousMap
open DifferentialGeometry.Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def KillsPi1 (f : C(X,Y)) : Prop := ∀ x g, FundamentalGroup.map f x g = 1

theorem killsPi1_of_nullhomotopic {f : C(X,Y)} (h : f.Nullhomotopic) : KillsPi1 f :=
  fundamentalGroup_map_eq_one_of_nullhomotopic f h

theorem fundamentalGroup_map_comp (f : C(X,Y)) (g : C(Y,Z)) (x : X) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  apply MonoidHom.ext
  intro a
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.map_comp

theorem KillsPi1.precomp {f : C(X,Y)} (hf : KillsPi1 f) (g : C(Z,X)) : KillsPi1 (f.comp g) := by
  intro z a
  rw [fundamentalGroup_map_comp]
  exact hf _ _

theorem KillsPi1.postcomp {f : C(X,Y)} (hf : KillsPi1 f) (g : C(Y,Z)) : KillsPi1 (g.comp f) := by
  intro x a
  rw [fundamentalGroup_map_comp]
  change FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) = 1
  rw [hf x a,map_one]

theorem loop_null_of_killsPi1 {f : C(X,Y)} (hf : KillsPi1 f) {x : X} (p : Path x x) :
    (p.map f.continuous).Homotopic (Path.refl (f x)) := by
  apply Path.Homotopic.Quotient.eq.mp
  exact congrArg CategoryTheory.End.asHom (hf x (FundamentalGroup.fromPath ⟦p⟧))

theorem killsPi1_of_loop_null (f : C(X,Y))
    (h : ∀ x (p : Path x x), (p.map f.continuous).Homotopic (Path.refl (f x))) : KillsPi1 f := by
  intro x g
  rcases g with ⟨g⟩
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.eq.mpr (h x p)

/-- A free homotopy transfers triviality at every basepoint; no stationary
basepoint-track assumption is required. -/
theorem killsPi1_of_homotopy {f g : C(X,Y)} (H : f.Homotopy g) (hg : KillsPi1 g) : KillsPi1 f := by
  apply killsPi1_of_loop_null
  intro x p
  apply (pathToCircle_nullhomotopic_iff (p.map f.continuous)).mp
  rw [pathToCircle_natural]
  have hnull := (pathToCircle_nullhomotopic_iff (p.map g.continuous)).mpr (loop_null_of_killsPi1 hg p)
  rw [pathToCircle_natural] at hnull
  obtain ⟨y,⟨K⟩⟩ := hnull
  exact ⟨y,⟨(H.compContinuousMap (pathToCircle p)).trans K⟩⟩

theorem killsPi1_iff_of_homotopy {f g : C(X,Y)} (H : f.Homotopy g) : KillsPi1 f ↔ KillsPi1 g :=
  ⟨killsPi1_of_homotopy H.symm,killsPi1_of_homotopy H⟩

theorem killsPi1_of_sigma {ι : Type*} {B : ι → Type*} [∀ k, TopologicalSpace (B k)]
    (f : C((Σ k,B k),Y)) (hf : ∀ k, KillsPi1 (f.comp (ContinuousMap.sigmaMk k))) : KillsPi1 f := by
  apply killsPi1_of_loop_null
  intro x p
  obtain ⟨k,g,hg⟩ := p.toContinuousMap.exists_lift_sigma
  have h0 : (⟨k,g 0⟩ : Σ k,B k) = x := by
    exact (congrFun (congrArg DFunLike.coe hg) 0).symm.trans p.source
  have h1 : (⟨k,g 1⟩ : Σ k,B k) = x := by
    exact (congrFun (congrArg DFunLike.coe hg) 1).symm.trans p.target
  have he : g 0 = g 1 := eq_of_heq (Sigma.mk.inj (h0.trans h1.symm)).2
  let q : Path (g 0) (g 0) := { toFun := g, continuous_toFun := g.continuous, source' := rfl, target' := he.symm }
  have hq := loop_null_of_killsPi1 (hf k) q
  subst x
  have hp : p = q.map (ContinuousMap.sigmaMk k).continuous := by
    apply DFunLike.ext
    intro t
    exact congrFun (congrArg DFunLike.coe hg) t
  rw [hp]
  exact hq



/-- Naturality of change of basepoint for the actual mapped loop class. -/
theorem map_changeBasepoint (f : C(X,Y)) {x z : X} (p : Path x z) (a : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
      (FundamentalGroup.map f x a) =
      FundamentalGroup.map f z (FundamentalGroup.fundamentalGroupMulEquivOfPath p a) := by
  let F := FundamentalGroupoid.map f
  let e := (CategoryTheory.Groupoid.isoEquivHom
    (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk z)).symm ⟦p⟧
  apply CategoryTheory.End.ext
  change ((F.mapIso e).conj (F.mapEnd _ a)).asHom = F.map (e.conj a).asHom
  exact (F.map_conj e a).symm

theorem killsPi1_of_at [PathConnectedSpace X] (f : C(X,Y)) (z : X)
    (hz : ∀ a, FundamentalGroup.map f z a = 1) : KillsPi1 f := by
  intro x a
  let p := PathConnectedSpace.somePath x z
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)).injective
  rw [map_changeBasepoint,hz,map_one]

end Poincare4D.AdjunctionGroupGeneration
