import B2CHalfBirthRead
import B2SNativeBirthHeight

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.HalfBirth
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def coordDomain : Set E5 := {y | y 0+y 1 ∈ Ioo (0:ℝ) 1}

def physicalInterior : Set HW := {x | (x.val.2 : ℝ) ∈ Ioo (0:ℝ) 1}

private theorem writeBirth_time (y : E5) (h : y 0+y 1 ∈ Icc (0:ℝ) 1) :
    ((writeBirth y).val.2 : ℝ) = y 0+y 1 := by
  change ((Set.projIcc (0:ℝ) 1 zero_le_one (coordinates.symm y+shift).2 : unitInterval):ℝ) = y 0+y 1
  have he : (coordinates.symm y+shift).2 = y 0+y 1 := add_zero _
  rw [he,Set.projIcc_of_mem zero_le_one h]

theorem writeBirth_continuous : Continuous writeBirth := by
  have h : Continuous (fun y : E5 => coordinates.symm y+shift) := coordinates.symm.continuous.add continuous_const
  exact lift_continuous.comp ((continuous_fst.comp h).prodMk
    ((continuous_projIcc (a := (0:ℝ)) (b := 1) (h := zero_le_one)).comp (continuous_snd.comp h)))

def halfChart : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 HW ∞ where
  toFun := writeBirth
  invFun := readBirth
  source := coordDomain
  target := physicalInterior
  map_source' := fun y hy => by
    change ((writeBirth y).val.2:ℝ) ∈ Ioo (0:ℝ) 1
    rw [writeBirth_time y (Ioo_subset_Icc_self hy)]
    exact hy
  map_target' := fun x hx => by
    change readBirth x 0 + readBirth x 1 ∈ Ioo (0:ℝ) 1
    rw [readBirth_zero,readBirth_one,show baseHeight x - 1/2 + ((x.val.2 : ℝ) - (baseHeight x - 1/2)) = x.val.2 by ring]
    exact hx
  left_inv' := fun y hy => readBirth_writeBirth y (Ioo_subset_Icc_self hy)
  right_inv' := fun x _ => writeBirth_readBirth x
  open_source := isOpen_Ioo.preimage ((continuous_apply 0).add (continuous_apply 1))
  open_target := isOpen_Ioo.preimage
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  contMDiffOn_toFun := by
    let z (y : E5) := coordinates.symm y+shift
    have hz : ContMDiff 𝓘(ℝ,E5) 𝓘(ℝ,Base×ℝ) ∞ z :=
      (coordinates.symm.toContinuousLinearMap.contDiff.add contDiff_const).contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hz
    have hz1 : ContMDiff 𝓘(ℝ,E5) 𝓘(ℝ,Base) ∞ (fun y => (z y).1) := contMDiff_fst.comp hz
    have hz2 : ContMDiff 𝓘(ℝ,E5) 𝓘(ℝ,ℝ) ∞ (fun y => (z y).2) := contMDiff_snd.comp hz
    have hj : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ (Set.projIcc (0:ℝ) 1 zero_le_one)
        (Icc (0:ℝ) 1) := contMDiffOn_projIcc
    have hm : MapsTo (fun y => (z y).2) coordDomain (Icc (0:ℝ) 1) := by
      intro y hy
      change (z y).2 ∈ Icc (0:ℝ) 1
      rw [show (z y).2 = y 0+y 1 from add_zero _]
      exact Ioo_subset_Icc_self hy
    exact lift_smooth.comp_contMDiffOn (hz1.contMDiffOn.prodMk (hj.comp hz2.contMDiffOn hm))
  contMDiffOn_invFun := readBirth_smooth.contMDiffOn

theorem physicalInterior_native {x : HW} (hx : x ∈ physicalInterior) :
    nativeModel.IsInteriorPoint x := by
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  change x ∉ nativeModel.boundary HW
  rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) cap]
  rintro (⟨a,rfl⟩ | ⟨a,rfl⟩)
  · exact (lt_irrefl (0:ℝ)) hx.1
  · exact (lt_irrefl (1:ℝ)) hx.2

end Poincare4D.B2S.HalfBirth
