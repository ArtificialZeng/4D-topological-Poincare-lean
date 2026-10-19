import Poincare4D.TwoKinkChildrenAttachment

/-! The two actual child disk fillings kill the two actual based tube
free generators, hence the entire induced parent fundamental-group map. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkActualChildren
open Set Topology ContinuousMap Function
open DifferentialGeometry.Topology
open TwoKinkFundamentalGroup TwoKinkBasedTubeGenerators

set_option backward.isDefEq.respectTransparency false in
theorem parent_kills_tubeBasedLoop (parentSign childSign : Bool→Bool) (k : Bool) :
    FundamentalGroup.map (parentInclusion parentSign childSign) (actualBasepoint parentSign)
      (FundamentalGroup.fromPath ⟦tubeBasedLoop parentSign k⟧)=1 := by
  have hc:=fundamentalGroup_map_eq_one_of_nullhomotopic
    ((parentInclusion parentSign childSign).comp (TwoKinkGeneratorTubes.coreCircle parentSign k))
    (attached_centerCircle_nullhomotopic parentSign childSign k) 0
    (FundamentalGroup.fromPath ⟦standardCircleLoop⟧)
  have hm : FundamentalGroup.fromPath
      ⟦(tubeCircleLoop parentSign k).map (parentInclusion parentSign childSign).continuous⟧=1 := by
    exact hc
  have hmr:=congrArg CategoryTheory.End.asHom hm
  change Path.Homotopic.Quotient.mk
    ((tubeCircleLoop parentSign k).map (parentInclusion parentSign childSign).continuous)=
      Path.Homotopic.Quotient.refl _ at hmr
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk
    ((tubeBasedLoop parentSign k).map (parentInclusion parentSign childSign).continuous)=
      Path.Homotopic.Quotient.refl _
  simp only [tubeBasedLoop,Path.map_trans,←Path.map_symm,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]
  rw [hmr,Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm]

theorem parent_kills_free_generator (parentSign childSign : Bool→Bool) (k : Bool) :
    FundamentalGroup.map (parentInclusion parentSign childSign) (actualBasepoint parentSign)
      (freeGroupEquivActual parentSign (FreeGroup.of k))=1 := by
  rw [freeGroup_generator_tubeLoop]
  exact parent_kills_tubeBasedLoop parentSign childSign k

theorem parent_map_comp_freeGroup_eq_one (parentSign childSign : Bool→Bool) :
    (FundamentalGroup.map (parentInclusion parentSign childSign) (actualBasepoint parentSign)).comp
      (freeGroupEquivActual parentSign).toMonoidHom=1 := by
  apply FreeGroup.ext_hom
  intro k
  exact parent_kills_free_generator parentSign childSign k

/-- Every parent loop class is killed by the actual lower inclusion into
the actual simultaneous two-child adjunction. Triviality is a conclusion. -/
theorem parent_fundamentalGroup_map_eq_one (parentSign childSign : Bool→Bool)
    (g : FundamentalGroup (Parent parentSign) (actualBasepoint parentSign)) :
    FundamentalGroup.map (parentInclusion parentSign childSign) (actualBasepoint parentSign) g=1 := by
  obtain ⟨w,rfl⟩:=(freeGroupEquivActual parentSign).surjective g
  exact DFunLike.congr_fun (parent_map_comp_freeGroup_eq_one parentSign childSign) w

theorem parent_fundamentalGroup_hom_eq_one (parentSign childSign : Bool→Bool) :
    FundamentalGroup.map (parentInclusion parentSign childSign) (actualBasepoint parentSign)=1 := by
  apply MonoidHom.ext
  exact parent_fundamentalGroup_map_eq_one parentSign childSign
end Poincare4D.TwoKinkActualChildren
