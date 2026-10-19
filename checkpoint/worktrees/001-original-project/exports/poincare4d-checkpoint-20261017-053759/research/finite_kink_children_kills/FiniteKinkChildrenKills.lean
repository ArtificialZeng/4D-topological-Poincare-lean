import Poincare4D.FiniteKinkChildrenAttachment
import Poincare4D.FinitePositiveGenerators

/-! The actual independently sized finite-kink child disks kill every actual
positive based canonical generator, hence the entire induced parent group map. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkActualChildren
open Set Topology ContinuousMap Function
open DifferentialGeometry.Topology
open FiniteKinkFundamentalGroup
variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem parent_kills_canonicalBasedLoop (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :
    FundamentalGroup.map (parentInclusion parentSign count childSign) (actualBasepoint parentSign)
      (FundamentalGroup.fromPath ⟦canonicalActualBasedLoop parentSign k⟧)=1 := by
  have hc:=fundamentalGroup_map_eq_one_of_nullhomotopic
    ((parentInclusion parentSign count childSign).comp (FiniteKinkCoreCircles.circleMap parentSign k))
    (attached_canonicalCircle_nullhomotopic parentSign count childSign k) 0
    (FundamentalGroup.fromPath ⟦TwoKinkFundamentalGroup.standardCircleLoop⟧)
  have hm : FundamentalGroup.fromPath
      ⟦(TwoKinkFundamentalGroup.standardCircleLoop.map (FiniteKinkCoreCircles.circleMap parentSign k).continuous).map (parentInclusion parentSign count childSign).continuous⟧=1 := by
    exact hc
  have hmr:=congrArg CategoryTheory.End.asHom hm
  change Path.Homotopic.Quotient.mk
    ((TwoKinkFundamentalGroup.standardCircleLoop.map (FiniteKinkCoreCircles.circleMap parentSign k).continuous).map (parentInclusion parentSign count childSign).continuous)=
      Path.Homotopic.Quotient.refl _ at hmr
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk
    ((canonicalActualBasedLoop parentSign k).map (parentInclusion parentSign count childSign).continuous)=
      Path.Homotopic.Quotient.refl _
  simp only [canonicalActualBasedLoop,circleBasedLoop,Path.map_trans,←Path.map_symm,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]
  rw [hmr,Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm]

theorem parent_kills_free_generator (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :
    FundamentalGroup.map (parentInclusion parentSign count childSign) (actualBasepoint parentSign)
      (freeGroupEquivActual parentSign (FreeGroup.of k))=1 := by
  rw [freeGroupEquivActual_canonical_based_loop]
  exact parent_kills_canonicalBasedLoop parentSign count childSign k

theorem parent_map_comp_freeGroup_eq_one (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) :
    (FundamentalGroup.map (parentInclusion parentSign count childSign) (actualBasepoint parentSign)).comp
      (freeGroupEquivActual parentSign).toMonoidHom=1 := by
  apply FreeGroup.ext_hom
  intro k
  exact parent_kills_free_generator parentSign count childSign k

/-- Every parent loop class is killed by the actual lower inclusion into
the actual simultaneous finite-family adjunction. Triviality is a conclusion. -/
theorem parent_fundamentalGroup_map_eq_one (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool)
    (g : FundamentalGroup (Parent parentSign) (actualBasepoint parentSign)) :
    FundamentalGroup.map (parentInclusion parentSign count childSign) (actualBasepoint parentSign) g=1 := by
  obtain ⟨w,rfl⟩:=(freeGroupEquivActual parentSign).surjective g
  exact DFunLike.congr_fun (parent_map_comp_freeGroup_eq_one parentSign count childSign) w

theorem parent_fundamentalGroup_hom_eq_one (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) :
    FundamentalGroup.map (parentInclusion parentSign count childSign) (actualBasepoint parentSign)=1 := by
  apply MonoidHom.ext
  exact parent_fundamentalGroup_map_eq_one parentSign count childSign
end Poincare4D.FiniteKinkActualChildren
