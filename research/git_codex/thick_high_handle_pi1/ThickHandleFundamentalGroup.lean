import ThickHandleOuterRetraction
import HighCellConnectedness

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContinuousMap

universe u
namespace Poincare4D.ThickHighHandlePi1
open DifferentialGeometry.Topology
open unitInterval

def outerPushPath {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) (q : outer k l φ) :
    Path q (outerLower k l φ (outerRetraction k l φ hφ q)) where
  toFun t:=pushRestricted k l φ (t,q)
  continuous_toFun:=(continuous_pushRestricted k l φ).comp
    (continuous_id.prodMk continuous_const)
  source':=pushRestricted_zero k l φ q
  target':=Subtype.ext (push_one_eq_lower_outerRetraction k l φ hφ q)

theorem pathConnected_outer {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (k l : ℕ) (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) :
    PathConnectedSpace (outer k l φ) where
  nonempty:=⟨outerLower k l φ (Classical.choice inferInstance)⟩
  joined q r:=⟨((outerPushPath k l φ hφ q).trans
    ((PathConnectedSpace.somePath (outerRetraction k l φ hφ q)
      (outerRetraction k l φ hφ r)).map (outerLower k l φ).continuous)).trans
        (outerPushPath k l φ hφ r).symm⟩

def outerInclusion {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : C(outer k l φ,H.Space k l φ) :=
  ⟨Subtype.val,continuous_subtype_val⟩

theorem outerLower_pi1_bijective {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) (x : X) :
    Bijective (FundamentalGroup.map (outerLower k l φ) x) := by
  have h:=fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    (outerHomotopyEquiv k l φ hφ) x (outerLower k l φ x) rfl
  have heq : FundamentalGroup.mapOfEq (outerHomotopyEquiv k l φ hφ).toFun rfl=
      FundamentalGroup.map (outerLower k l φ) x := by
    apply MonoidHom.ext
    intro g
    exact eq_of_heq (VanKampen.fundamentalGroup_mapOfEq_heq_map
      (outerHomotopyEquiv k l φ hφ).toFun x (outerLower k l φ x) rfl g)
  rw [←heq]
  exact h

theorem outerInclusion_pi1_bijective {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (k l : ℕ) (hk : 3≤k)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) (q : outer k l φ) :
    Bijective (FundamentalGroup.map (outerInclusion k l φ) q) := by
  let _ : PathConnectedSpace (outer k l φ):=pathConnected_outer k l φ hφ
  let _ : ContractibleSpace (inner k l φ):=contractible_inner k l φ
  let _ : SimplyConnectedSpace (inner k l φ):=SimplyConnectedSpace.ofContractible _
  let _ : SimplyConnectedSpace ↑(outer k l φ ∩ inner k l φ):=simplyConnected_overlap k l hk φ
  let q₀ : ↑(outer k l φ ∩ inner k l φ):=overlapBasepoint k l hk φ
  have h₀ : Bijective (FundamentalGroup.map (outerInclusion k l φ) ⟨q₀.val,q₀.2.1⟩) := by
    let e:=VanKampen.fundamentalGroupLeftToAmbientEquivOfSimplyConnected
      (outer k l φ) (inner k l φ) (isOpen_outer k l φ) (isOpen_inner k l φ)
      (outer_union_inner k l φ) q₀.val q₀.2
    have heq : (↑e : FundamentalGroup (outer k l φ) ⟨q₀.val,q₀.2.1⟩ →*
        FundamentalGroup (H.Space k l φ) q₀.val)=
        FundamentalGroup.map (outerInclusion k l φ) ⟨q₀.val,q₀.2.1⟩ := by
      rw [VanKampen.fundamentalGroupLeftToAmbientEquivOfSimplyConnected_toMonoidHom]
      change FundamentalGroup.mapOfEq (VanKampen.subsetToAmbient (outer k l φ))
        (VanKampen.leftBasepoint_toAmbient (outer k l φ) q₀.val q₀.2.1)=_
      apply MonoidHom.ext
      intro g
      exact eq_of_heq (VanKampen.fundamentalGroup_mapOfEq_heq_map
        (VanKampen.subsetToAmbient (outer k l φ)) ⟨q₀.val,q₀.2.1⟩ q₀.val
        (VanKampen.leftBasepoint_toAmbient (outer k l φ) q₀.val q₀.2.1) g)
    rw [←heq]
    exact e.bijective
  exact fundamentalGroup_map_bijective_of_pathConnected (outerInclusion k l φ)
    q ⟨q₀.val,q₀.2.1⟩ h₀

/-- The REAL original thick-handle lower map, with arbitrary normal-coordinate
 dependence of phi. No factorization through a core attaching sphere. -/
theorem highHandleLower_bijective {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (k l : ℕ) (hk : 3≤k) (φ : Handle.AttachingRegion k l→X)
    (hφ : Continuous φ) (x : X) :
    Bijective (FundamentalGroup.map (lowerContinuousMap k l φ) x) := by
  have hfactor : lowerContinuousMap k l φ=(outerInclusion k l φ).comp (outerLower k l φ) := by
    ext y;rfl
  rw [hfactor]
  have hmap : FundamentalGroup.map ((outerInclusion k l φ).comp (outerLower k l φ)) x=
      (FundamentalGroup.map (outerInclusion k l φ) (outerLower k l φ x)).comp
        (FundamentalGroup.map (outerLower k l φ) x) := by
    ext g
    exact Path.Homotopic.Quotient.map_comp
  rw [hmap]
  exact (outerInclusion_pi1_bijective k l hk φ hφ (outerLower k l φ x)).comp
    (outerLower_pi1_bijective k l φ hφ x)

def highHandleLowerEquiv {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (k l : ℕ) (hk : 3≤k) (φ : Handle.AttachingRegion k l→X)
    (hφ : Continuous φ) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup (H.Space k l φ) (Handle.lower φ x) :=
  MulEquiv.ofBijective (FundamentalGroup.map (lowerContinuousMap k l φ) x)
    (highHandleLower_bijective k l hk φ hφ x)

@[simp] theorem highHandleLowerEquiv_toMonoidHom {X : Type u}
    [TopologicalSpace X] [PathConnectedSpace X] (k l : ℕ) (hk : 3≤k)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) (x : X) :
    (highHandleLowerEquiv k l hk φ hφ x).toMonoidHom=
      FundamentalGroup.map (lowerContinuousMap k l φ) x := rfl

theorem pathConnected_handleAdjunction {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (k l : ℕ) (hk : 3≤k) (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) :
    PathConnectedSpace (H.Space k l φ) := by
  let _ : PathConnectedSpace (outer k l φ):=pathConnected_outer k l φ hφ
  let _ : ContractibleSpace (inner k l φ):=contractible_inner k l φ
  have ho : IsPathConnected (outer k l φ):=isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hi : IsPathConnected (inner k l φ):=isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hboth : (outer k l φ ∩ inner k l φ).Nonempty:=
    ⟨(overlapBasepoint k l hk φ).val,(overlapBasepoint k l hk φ).2⟩
  apply pathConnectedSpace_iff_univ.mpr
  rw [←outer_union_inner k l φ]
  exact ho.union hi hboth

theorem highHandle_simplyConnected_iff {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (k l : ℕ) (hk : 3≤k) (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) :
    SimplyConnectedSpace X ↔ SimplyConnectedSpace (H.Space k l φ) := by
  let _:=pathConnected_handleAdjunction k l hk φ hφ
  let x : X:=Classical.choice inferInstance
  let e:=highHandleLowerEquiv k l hk φ hφ x
  rw [HighIndexCellPi1.simplyConnected_iff_based_pi1_trivial x,
    HighIndexCellPi1.simplyConnected_iff_based_pi1_trivial (Handle.lower φ x)]
  constructor
  · intro hx g
    obtain ⟨z,rfl⟩:=e.surjective g
    exact (congrArg e (hx z)).trans (map_one e)
  · intro hy g
    apply e.injective
    exact (hy (e g)).trans (map_one e).symm

/-- Literal five-dimensional index3 handle D3 x D2. -/
theorem threeTwoHandleLower_bijective {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (φ : Handle.AttachingRegion 3 2→X) (hφ : Continuous φ) (x : X) :
    Bijective (FundamentalGroup.map (lowerContinuousMap 3 2 φ) x) :=
  highHandleLower_bijective 3 2 (by omega) φ hφ x

/-- Literal five-dimensional index4 handle D4 x D1. -/
theorem fourOneHandleLower_bijective {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (φ : Handle.AttachingRegion 4 1→X) (hφ : Continuous φ) (x : X) :
    Bijective (FundamentalGroup.map (lowerContinuousMap 4 1 φ) x) :=
  highHandleLower_bijective 4 1 (by omega) φ hφ x

end Poincare4D.ThickHighHandlePi1
