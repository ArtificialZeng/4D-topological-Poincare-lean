import HighCellConnectedness

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContinuousMap

universe u
namespace Poincare4D.HighIndexCellPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.CellAttachment

/-- Genuine FINITE dependent original cell-adjunction sequence. Each
successor target is literally the old CellAdjunctionSpace, and its map is
literally the lower inclusion composed with the preceding original map.
No desired pi1 isomorphism, working piece or topology transport is a field. -/
inductive HighCellSequence (X : Type u) [TopologicalSpace X] :
    ∀ (Y : Type u) [TopologicalSpace Y], C(X,Y)→Type (u+1)
  | nil : HighCellSequence X X (ContinuousMap.id X)
  | attach {Y : Type u} [TopologicalSpace Y] {i : C(X,Y)}
      (previous : HighCellSequence X Y i) (k : ℕ) (hk : 3≤k)
      (φ : CellBoundary k→Y) (hφ : Continuous φ) :
      HighCellSequence X (CellAdjunctionSpace k φ)
        ((cellAdjunctionLowerContinuousMap k φ).comp i)

namespace HighCellSequence
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {i : C(X,Y)}

/-- All intermediate/terminal path connectedness is derived from the
literal attachment construction and connected original X. -/
theorem targetPathConnected [PathConnectedSpace X] (S : HighCellSequence X Y i) :
    PathConnectedSpace Y := by
  induction S with
  | nil => infer_instance
  | attach previous k hk φ hφ ih =>
    let _ := ih
    exact pathConnected_cellAdjunction k hk φ hφ

/-- The map is THE literal finite composite of original lower inclusions. -/
theorem map_bijective [PathConnectedSpace X] (S : HighCellSequence X Y i) (x : X) :
    Bijective (FundamentalGroup.map i x) := by
  induction S with
  | nil =>
    change Bijective ((FundamentalGroupoid.map (ContinuousMap.id X)).mapEnd _)
    rw [FundamentalGroupoid.map_id]
    exact bijective_id
  | @attach Z _ j previous k hk φ hφ ih =>
    let _ : PathConnectedSpace Z := previous.targetPathConnected
    have hmap : FundamentalGroup.map ((cellAdjunctionLowerContinuousMap k φ).comp j) x=
        (FundamentalGroup.map (cellAdjunctionLowerContinuousMap k φ) (j x)).comp
          (FundamentalGroup.map j x) := by
      ext g
      exact Path.Homotopic.Quotient.map_comp
    rw [hmap]
    exact (highCellAdjunctionLower_bijective k hk φ hφ (j x)).comp ih

/-- Constructed group isomorphism, retaining exact original inclusion map. -/
def pi1Equiv [PathConnectedSpace X] (S : HighCellSequence X Y i) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (i x) :=
  MulEquiv.ofBijective (FundamentalGroup.map i x) (S.map_bijective x)

@[simp] theorem pi1Equiv_toMonoidHom [PathConnectedSpace X]
    (S : HighCellSequence X Y i) (x : X) :
    (S.pi1Equiv x).toMonoidHom=FundamentalGroup.map i x := rfl

/-- Simple connectivity may be transferred only along this ACTUAL supplied
finite construction. No unconstructed middle or working piece is inferred. -/
theorem simplyConnected_iff [PathConnectedSpace X] (S : HighCellSequence X Y i) :
    SimplyConnectedSpace X ↔ SimplyConnectedSpace Y := by
  let _ := S.targetPathConnected
  let x : X := Classical.choice inferInstance
  let e := S.pi1Equiv x
  rw [simplyConnected_iff_based_pi1_trivial x,simplyConnected_iff_based_pi1_trivial (i x)]
  constructor
  · intro hx g
    obtain ⟨q,rfl⟩ := e.surjective g
    exact (congrArg e (hx q)).trans (map_one e)
  · intro hy q
    apply e.injective
    exact (hy (e q)).trans (map_one e).symm
end HighCellSequence

end Poincare4D.HighIndexCellPi1
