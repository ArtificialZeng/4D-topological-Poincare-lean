import ThickHandleFundamentalGroup

noncomputable section
set_option autoImplicit false
open Function
open scoped ContinuousMap

universe u
namespace Poincare4D.ThickHighHandlePi1
open DifferentialGeometry.Topology

/-- Genuine successive THICK handles, with arbitrary continuous maps on
entire S^(k-1) x D^l. Targets/maps are literal original adjunctions/composites. -/
inductive HighHandleSequence (X : Type u) [TopologicalSpace X] :
    ∀ (Y : Type u) [TopologicalSpace Y],C(X,Y)→Type (u+1)
  | nil : HighHandleSequence X X (ContinuousMap.id X)
  | attach {Y : Type u} [TopologicalSpace Y] {i : C(X,Y)}
      (previous : HighHandleSequence X Y i) (k l : ℕ) (hk : 3≤k)
      (φ : Handle.AttachingRegion k l→Y) (hφ : Continuous φ) :
      HighHandleSequence X (Handle.AdjunctionSpace k l φ) ((lowerContinuousMap k l φ).comp i)

namespace HighHandleSequence
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {i : C(X,Y)}

theorem targetPathConnected [PathConnectedSpace X] (S : HighHandleSequence X Y i) :
    PathConnectedSpace Y := by
  induction S with
  | nil=>infer_instance
  | attach previous k l hk φ hφ ih=>
    let _:=ih
    exact pathConnected_handleAdjunction k l hk φ hφ

theorem map_bijective [PathConnectedSpace X] (S : HighHandleSequence X Y i) (x : X) :
    Bijective (FundamentalGroup.map i x) := by
  induction S with
  | nil=>
    change Bijective ((FundamentalGroupoid.map (ContinuousMap.id X)).mapEnd _)
    rw [FundamentalGroupoid.map_id]
    exact bijective_id
  | @attach Z _ j previous k l hk φ hφ ih=>
    let _ : PathConnectedSpace Z:=previous.targetPathConnected
    have hmap : FundamentalGroup.map ((lowerContinuousMap k l φ).comp j) x=
        (FundamentalGroup.map (lowerContinuousMap k l φ) (j x)).comp (FundamentalGroup.map j x) := by
      ext g
      exact Path.Homotopic.Quotient.map_comp
    rw [hmap]
    exact (highHandleLower_bijective k l hk φ hφ (j x)).comp ih

def pi1Equiv [PathConnectedSpace X] (S : HighHandleSequence X Y i) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (i x) :=
  MulEquiv.ofBijective (FundamentalGroup.map i x) (S.map_bijective x)

@[simp] theorem pi1Equiv_toMonoidHom [PathConnectedSpace X]
    (S : HighHandleSequence X Y i) (x : X) :
    (S.pi1Equiv x).toMonoidHom=FundamentalGroup.map i x := rfl

theorem simplyConnected_iff [PathConnectedSpace X] (S : HighHandleSequence X Y i) :
    SimplyConnectedSpace X ↔ SimplyConnectedSpace Y := by
  let _:=S.targetPathConnected
  let x : X:=Classical.choice inferInstance
  let e:=S.pi1Equiv x
  rw [HighIndexCellPi1.simplyConnected_iff_based_pi1_trivial x,
    HighIndexCellPi1.simplyConnected_iff_based_pi1_trivial (i x)]
  constructor
  · intro hx g
    obtain ⟨q,rfl⟩:=e.surjective g
    exact (congrArg e (hx q)).trans (map_one e)
  · intro hy q
    apply e.injective
    exact (hy (e q)).trans (map_one e).symm
end HighHandleSequence

end Poincare4D.ThickHighHandlePi1
