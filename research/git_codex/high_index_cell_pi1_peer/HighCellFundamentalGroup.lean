import HighCellOverlap

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContinuousMap

universe u
namespace Poincare4D.HighIndexCellPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.CellAttachment

/-- van Kampen on the EXISTING generic original two-piece cover, using the
proved actual overlap SC and actual radial contraction of the inner part. -/
theorem high_outerInclusion_bijective {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (k : ℕ) (hk : 3≤k)
    (φ : CellBoundary k→X) (hφ : Continuous φ) (q : outer k φ) :
    Bijective (FundamentalGroup.map (outerInclusion k φ) q) := by
  let _ : PathConnectedSpace (outer k φ) := pathConnectedSpace_outer k φ hφ
  let _ : ContractibleSpace (inner k φ) := contractibleSpace_inner k φ
  let _ : SimplyConnectedSpace (inner k φ) := SimplyConnectedSpace.ofContractible _
  let _ : SimplyConnectedSpace ↑(outer k φ ∩ inner k φ) := simplyConnected_overlap k hk φ
  let q₀ : ↑(outer k φ ∩ inner k φ) := highOverlapBasepoint k hk φ
  have h₀ : Bijective (FundamentalGroup.map (outerInclusion k φ) ⟨q₀.val,q₀.property.1⟩) := by
    let e := DifferentialGeometry.Topology.VanKampen.fundamentalGroupLeftToAmbientEquivOfSimplyConnected
      (outer k φ) (inner k φ) (isOpen_outer k φ) (isOpen_inner k φ)
        (outer_union_inner k φ) q₀.val q₀.property
    have heq : (↑e : FundamentalGroup (outer k φ) ⟨q₀.val,q₀.property.1⟩ →*
        FundamentalGroup (CellAdjunctionSpace k φ) q₀.val)=
        FundamentalGroup.map (outerInclusion k φ) ⟨q₀.val,q₀.property.1⟩ := by
      rw [DifferentialGeometry.Topology.VanKampen.fundamentalGroupLeftToAmbientEquivOfSimplyConnected_toMonoidHom]
      change FundamentalGroup.mapOfEq
        (DifferentialGeometry.Topology.VanKampen.subsetToAmbient (outer k φ))
        (DifferentialGeometry.Topology.VanKampen.leftBasepoint_toAmbient
          (outer k φ) q₀.val q₀.property.1)=_
      apply MonoidHom.ext
      intro g
      exact eq_of_heq
        (DifferentialGeometry.Topology.VanKampen.fundamentalGroup_mapOfEq_heq_map
          (DifferentialGeometry.Topology.VanKampen.subsetToAmbient (outer k φ))
          ⟨q₀.val,q₀.property.1⟩ q₀.val
          (DifferentialGeometry.Topology.VanKampen.leftBasepoint_toAmbient
            (outer k φ) q₀.val q₀.property.1) g)
    rw [←heq]
    exact e.bijective
  exact fundamentalGroup_map_bijective_of_pathConnected (outerInclusion k φ)
    q ⟨q₀.val,q₀.property.1⟩ h₀

/-- The induced map of the literal OLD lower inclusion is bijective for
EVERY k>=3. The k=3 case reuses the existing reference theorem exactly. -/
theorem highCellAdjunctionLower_bijective {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (k : ℕ) (hk : 3≤k)
    (φ : CellBoundary k→X) (hφ : Continuous φ) (x : X) :
    Bijective (FundamentalGroup.map (cellAdjunctionLowerContinuousMap k φ) x) := by
  by_cases hthree : k=3
  · subst k
    exact fundamentalGroup_cellAdjunctionLower_bijective φ hφ x
  · let lower := outerLower k φ
    let inclusion := outerInclusion k φ
    have heq : cellAdjunctionLowerContinuousMap k φ=inclusion.comp lower := by
      ext y
      rfl
    rw [heq]
    have hmap : FundamentalGroup.map (inclusion.comp lower) x=
        (FundamentalGroup.map inclusion (lower x)).comp (FundamentalGroup.map lower x) := by
      ext g
      exact Path.Homotopic.Quotient.map_comp
    rw [hmap]
    exact (high_outerInclusion_bijective k hk φ hφ (lower x)).comp
      (fundamentalGroup_outerLower_bijective k φ hφ x)

/-- This isomorphism is literally induced by the original attached-space
lower map, not an arbitrary isomorphism between unrelated groups. -/
def highCellAdjunctionLowerEquiv {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (k : ℕ) (hk : 3≤k)
    (φ : CellBoundary k→X) (hφ : Continuous φ) (x : X) :
    FundamentalGroup X x ≃*
      FundamentalGroup (CellAdjunctionSpace k φ) (adjunctionLower φ x) :=
  MulEquiv.ofBijective (FundamentalGroup.map (cellAdjunctionLowerContinuousMap k φ) x)
    (highCellAdjunctionLower_bijective k hk φ hφ x)

@[simp] theorem highCellAdjunctionLowerEquiv_toMonoidHom
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (k : ℕ) (hk : 3≤k) (φ : CellBoundary k→X) (hφ : Continuous φ) (x : X) :
    (highCellAdjunctionLowerEquiv k hk φ hφ x).toMonoidHom=
      FundamentalGroup.map (cellAdjunctionLowerContinuousMap k φ) x := rfl

/-- In particular the previously missing actual four-cell inclusion. -/
theorem fourCellAdjunctionLower_bijective {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (φ : CellBoundary 4→X) (hφ : Continuous φ) (x : X) :
    Bijective (FundamentalGroup.map (cellAdjunctionLowerContinuousMap 4 φ) x) :=
  highCellAdjunctionLower_bijective 4 (by omega) φ hφ x

end Poincare4D.HighIndexCellPi1
