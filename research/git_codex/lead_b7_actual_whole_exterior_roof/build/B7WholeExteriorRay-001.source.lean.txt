import B7Theorem42ActualPlacement
import B7RoofDeformation

/-! Exact range of the accepted thinning on the original pinned positive rays. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped ContinuousMap
namespace Poincare4D.B7WholeExterior
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3 (GeometricTower)
open PlacementContract (BlockSpine)
open Thm51Rows34.R2 (BlockPin)
open DifferentialGeometry.Topology
open B7Thinning B7Theorem42Actual
open ActualPlumbingMappingCylinder (PositiveTime unitTime)
open ActualLowSpinePi1Proof (rayHomeo)

private theorem product_mem_vertical {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A, X)) (d : C(A, ℝ)) (hp : ∀ a, 0 < d a) (hl : ∀ a, d a ≤ 1)
    (p : A) (t : unitInterval) (ht : 0 < (t : ℝ)) :
    mappingCylinderProduct f (p,t) ∈ range (verticalCylinder f d hp hl) ↔ (t : ℝ) ≤ d p := by
  have ht₀ : t ≠ 0 := fun he => ht.ne' (congrArg Subtype.val he)
  constructor
  · rintro ⟨z,hz⟩
    rcases cylinder_cases f z with ⟨q,rfl⟩ | ⟨c,rfl⟩
    · rw [verticalCylinder_product] at hz
      have he := product_eq_of_nonzero f ht₀ hz.symm
      have ha : p = q.1 := congrArg Prod.fst he
      have hs : (t : ℝ) = d q.1 * (q.2 : ℝ) := congrArg (fun x => x.2.val) he
      rw [hs, ha]
      calc
        d q.1 * (q.2 : ℝ) ≤ d q.1 * 1 :=
          mul_le_mul_of_nonneg_left q.2.property.2 (hp q.1).le
        _ = _ := mul_one _
    · rw [verticalCylinder_core] at hz
      have h := (mappingCylinder_product_eq_original_iff f (p,t) c).mp hz.symm
      exact (ht₀ h.1).elim
  · intro h
    let u : unitInterval := ⟨(t : ℝ) / d p, div_nonneg ht.le (hp p).le,
      (div_le_iff₀ (hp p)).2 (by simpa using h)⟩
    refine ⟨mappingCylinderProduct f (p,u), ?_⟩
    rw [verticalCylinder_product]
    apply congrArg (mappingCylinderProduct f)
    refine Prod.ext (show (p,u).1 = p from rfl) ?_
    apply Subtype.ext
    change d p * ((t : ℝ) / d p) = (t : ℝ)
    rw [mul_comm, div_mul_cancel₀ _ (hp p).ne']

variable {Q : LevelTree}

/-- The scale of the accepted root map, with its original compact retained locus. -/
def thinningScale (Q : LevelTree) :
    RootScale Q (retained Q (half Q) (half_pos Q) (half_lt_one Q)) :=
  rootScale Q _ (isCompact_retained Q (half Q) (half_pos Q) (half_lt_one Q))

/-- The pinned cylinder and the roof ray use the same original block homotopy. -/
theorem pinned_cylinder_ray (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : RootPositive Q) (t : unitInterval) :
    (rootSpine G).cylinder (mappingCylinderProduct (rootSpine G).collapse (p,t)) =
      ActualKinkyBlockMappingCylinder.blockRay (B7Roof.sign Q) (p,t) := by
  let g (S : BlockSpine (RootSign Q)) := S.cylinder (mappingCylinderProduct S.collapse (p,t))
  calc
    g (rootSpine G) = g (BlockSpineInstances.blockSpine (RootSign Q)) :=
      congrArg g (pin 0 (rootVertex Q))
    _ = BlockSpineConstruction.cylinderProductCandidate (RootSign Q) (p,t) := rfl
    _ = FiniteKinkRetraction.homotopyFun (RootSign Q) (unitInterval.symm t,p.val) := rfl
    _ = _ := rfl

/-- The exact range read for every positive height in the actual pinned cylinder. -/
theorem rootMap_ray_iff (G : GeometricTower Q 3) (pin : BlockPin G) (K : Collars Q)
    (p : RootPositive Q) (t : unitInterval) (ht : 0 < (t : ℝ)) :
    B7Roof.rootBlock Q (ActualKinkyBlockMappingCylinder.blockRay (B7Roof.sign Q) (p,t)) ∈
      range (rootMap G K) ↔ (t : ℝ) ≤ (thinningScale Q).scale p := by
  let S := rootSpine G
  let f := S.collapse
  let H := rootMotion (fun i => K.seam i.val) (half Q) (half_pos Q) (half_lt_one Q)
  let d := thinningScale Q
  let σ := (Homeomorph.prodComm (RootPositive Q) unitInterval).trans
    (H.move.trans (Homeomorph.prodComm unitInterval (RootPositive Q)))
  have hσ₀ (a : RootPositive Q) : σ (a,0) = (a,0) := by
    change ((H.move (0,a)).2, (H.move (0,a)).1) = _
    rw [H.zero]
  let U := angularCylinder f σ hσ₀
  let V := verticalCylinder f d.scale d.pos d.le_one
  have hmap (x : RootBlock Q) : rootMap G K x =
      B7Roof.rootBlock Q (S.cylinder (V (U (S.cylinder.symm x)))) := rfl
  rw [← pinned_cylinder_ray G pin, ← product_mem_vertical f d.scale d.pos d.le_one p t ht]
  constructor
  · rintro ⟨x,hx⟩
    rw [hmap] at hx
    exact ⟨U (S.cylinder.symm x),
      S.cylinder.injective ((B7Roof.rootBlock_embedding Q).injective hx)⟩
  · rintro ⟨z,hz⟩
    refine ⟨S.cylinder (U.symm z),?_⟩
    rw [hmap, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply, hz]

/-- The same range read in the coordinates used by the actual roof deformation. -/
theorem rootMap_rayHomeo_iff (G : GeometricTower Q 3) (pin : BlockPin G) (K : Collars Q)
    (p : RootPositive Q) (t : PositiveTime) :
    B7Roof.rootBlock Q (rayHomeo (B7Roof.sign Q) (p,t)).val ∈ range (rootMap G K) ↔
      (t : ℝ) ≤ (thinningScale Q).scale p := by
  rw [ActualLowSpinePi1Proof.rayHomeo_val]
  exact rootMap_ray_iff G pin K p (unitTime t) t.property.1

end Poincare4D.B7WholeExterior
