import CornerSmoothPrimitives
import DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Manifold

abbrev NativeChart5 := ModelProd Euclidean4 (EuclideanHalfSpace 1)

def splitFour : Euclidean4 ≃L[ℝ] (ℝ×EuclideanSpace ℝ (Fin 3)) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean4])

/-- A genuine local change of the ordinary native chart model. A free
coordinate becomes a strictly positive inactive cut normal; the physical
normal is preserved. The shift is later chosen from the actual center. -/
def nativeInactiveCutChart (c : ℝ) :
    PartialDiffeomorph nativeModel cornerModel5 NativeChart5 Corner5 ∞ where
  toFun v := cornerOfCoordinates ((splitFour v.1).1+c) (splitFour v.1).2 (v.2.val 0)
  invFun u := (splitFour.symm (u.1.val 0-c,u.2.1),u.2.2)
  source := {v | 0<(splitFour v.1).1+c}
  target := {u | 0<u.1.val 0}
  map_source' := by
    intro v hv
    change 0<(halfLineOfReal ((splitFour v.1).1+c)).val 0
    rw [halfLineOfReal_readout hv.le]
    exact hv
  map_target' := by
    intro u hu
    change 0<(splitFour (splitFour.symm (u.1.val 0-c,u.2.1))).1+c
    rw [splitFour.apply_symm_apply]
    change 0<u.1.val 0 at hu
    dsimp only [Prod.fst]
    linarith
  left_inv' := by
    intro v hv
    change (splitFour.symm ((halfLineOfReal ((splitFour v.1).1+c)).val 0-c,
      (splitFour v.1).2),halfLineOfReal (v.2.val 0))=v
    rw [halfLineOfReal_readout hv.le]
    have hh : (splitFour v.1).1+c-c=(splitFour v.1).1 := by ring
    rw [hh,splitFour.symm_apply_apply]
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      ext i
      rw [Subsingleton.elim i 0]
      exact halfLineOfReal_readout v.2.property
  right_inv' := by
    intro u hu
    change cornerOfCoordinates
      ((splitFour (splitFour.symm (u.1.val 0-c,u.2.1))).1+c)
      (splitFour (splitFour.symm (u.1.val 0-c,u.2.1))).2 (u.2.2.val 0)=u
    rw [splitFour.apply_symm_apply]
    have hh : u.1.val 0-c+c=u.1.val 0 := by ring
    rw [hh]
    apply Prod.ext
    · apply Subtype.ext
      ext i
      rw [Subsingleton.elim i 0]
      exact halfLineOfReal_readout u.1.property
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        ext i
        rw [Subsingleton.elim i 0]
        exact halfLineOfReal_readout u.2.2.property
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  contMDiffOn_toFun := by
    have hb : ContMDiff nativeModel 𝓘(ℝ,Euclidean4) ∞ (fun v : NativeChart5 => v.1) := by
      change ContMDiff nativeModel 𝓘(ℝ,Euclidean4) ∞ (fun v : NativeChart5 => (nativeModel v).1)
      exact contDiff_fst.contMDiff.comp (nativeModel.contMDiff (n:=∞))
    have hf := splitFour.contDiff.contMDiff.comp hb
    have hd : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (fun v : NativeChart5 => v.2.val 0) := by
      let L : (Euclidean4×EuclideanSpace ℝ (Fin 1))→L[ℝ] ℝ :=
        (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 1 => ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ Euclidean4 (EuclideanSpace ℝ (Fin 1)))
      exact L.contDiff.contMDiff.comp (nativeModel.contMDiff (n:=∞))
    exact contMDiffOn_cornerOfCoordinates
      (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).contMDiff.comp hf).add contMDiff_const).contMDiffOn
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))).contMDiff.comp hf).contMDiffOn hd.contMDiffOn
      (fun _ hv => hv.le) (fun v _ => v.2.property)
  contMDiffOn_invFun := by
    have hL : ContMDiff cornerModel5 (𝓡 1) ∞ (fun u : Corner5 => u.2.2.val) := by
      let L : CornerVector5→L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 1))).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 3)×EuclideanSpace ℝ (Fin 1)))
      exact L.contDiff.contMDiff.comp (cornerModel5.contMDiff (n:=∞))
    have harg : ContMDiff cornerModel5 𝓘(ℝ,Euclidean4) ∞
        (fun u : Corner5 => splitFour.symm (u.1.val 0-c,u.2.1)) :=
      splitFour.symm.contDiff.contMDiff.comp
        ((corner_first_normal_smooth.sub contMDiff_const).prodMk_space corner_foot_smooth)
    have hG := harg.prodMk_space hL
    apply ((nativeModel.contMDiffOn_symm (n:=∞)).comp hG.contMDiffOn
      (fun u _ => ⟨(splitFour.symm (u.1.val 0-c,u.2.1),u.2.2),rfl⟩)).congr
    intro u _
    exact (nativeModel.left_inv (splitFour.symm (u.1.val 0-c,u.2.1),u.2.2)).symm

@[simp] theorem nativeInactiveCutChart_last (c : ℝ) (v : NativeChart5) :
    ((nativeInactiveCutChart c) v).2.2.val 0=v.2.val 0 :=
  halfLineOfReal_readout v.2.property

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The original native chart is smooth in both directions, with the
actual native model. No boundaryless instance is introduced. -/
def actualNativeSmoothChart (w : CappedCylinder (U:Set P)) :
    PartialDiffeomorph nativeModel nativeModel (CappedCylinder (U:Set P)) NativeChart5 ∞ where
  __ := chartAt NativeChart5 w
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

end Poincare4D.ActualCompactSlabCorners
