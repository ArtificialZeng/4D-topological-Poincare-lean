import OriginalPortRayBoundary
import PortPositiveRetiming

/-! Consume Claude's exact coordinate homeomorphism 35ac5dce3 on the SAME
original wide chart and blockRay. The result is actual geometric uniqueness
and coverage of the local swept punctured tube, not an abstract model only. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing FiniteKinkGeneratorTubes
open ActualReembeddingContract ActualKinkyBlockMappingCylinder
open ActualStageSpineRelativeCollapse ActualAttachingCoreNDR
open PortPositiveRetimingNext (PosTime PuncturedClosedDisk)
open PortPositiveRetimingProof (toUnit continuous_toUnit retiming)
variable {n : ℕ}

abbrev PositiveCoordinates := loopCircle × (NormalDirection × (unitInterval × PosTime))
abbrev OldPositiveCoordinates (R : ℝ) := loopCircle × (PuncturedClosedDisk R × PosTime)

variable (sign : Fin n → Bool) (k : Fin n) (W R : ℝ)
variable (hscope : univ ×ˢ closedBall (0 : Plane) W ⊆ originalOpenCoordinates sign k)
variable (hR : 0<R) (hRW : R<W)
variable (hsmall : ExplicitFiniteGeneratorTubes.radius sign k < R)

def diskInclusion (w : PuncturedClosedDisk R) : ball (0 : Plane) W :=
  ⟨w.val,mem_ball_zero_iff.mpr (w.property.2.trans_lt hRW)⟩

def oldCoordinateRay : C(OldPositiveCoordinates R,Block sign) where
  toFun p := blockRay sign
    (widePositiveChart sign k W hscope (p.1,diskInclusion W R hRW p.2.1),toUnit p.2.2)
  continuous_toFun := by
    apply (blockRay sign).continuous.comp
    apply Continuous.prodMk
    · apply (widePositiveChart sign k W hscope).continuous.comp
      exact continuous_fst.prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).subtype_mk _)
    · exact continuous_toUnit.comp (continuous_snd.comp continuous_snd)

def positivePortRay : C(PositiveCoordinates,Block sign) where
  toFun p := portRay sign k W R hscope hR hRW hsmall
    (p.1,(p.2.1,(p.2.2.1,toUnit p.2.2.2)))
  continuous_toFun := by
    apply (portRay sign k W R hscope hR hRW hsmall).continuous.comp
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_toUnit.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

def sourceRetiming : PositiveCoordinates ≃ₜ OldPositiveCoordinates R :=
  (Homeomorph.refl loopCircle).prodCongr (retiming R hR (ExplicitFiniteGeneratorTubes.radius sign k/R)
    (div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) hR) ((div_lt_one hR).mpr hsmall))

theorem positivePortRay_retiming (p : PositiveCoordinates) :
    positivePortRay sign k W R hscope hR hRW hsmall p =
      oldCoordinateRay sign k W R hscope hRW (sourceRetiming sign k R hR hsmall p) := rfl

theorem oldCoordinateRay_injective : Injective (oldCoordinateRay sign k W R hscope hRW) := by
  rintro ⟨z,w,s⟩ ⟨z',w',s'⟩ he
  change positiveRay sign
    (widePositiveChart sign k W hscope (z,diskInclusion W R hRW w),s) =
      positiveRay sign (widePositiveChart sign k W hscope (z',diskInclusion W R hRW w'),s') at he
  have hi := positiveRay_injective sign he
  have hb := (isOpenEmbedding_widePositiveChart sign k W hscope).injective (congrArg Prod.fst hi)
  have hz := congrArg Prod.fst hb
  have ht := congrArg Prod.snd hi
  have hw : w=w' := Subtype.ext (congrArg (fun p : loopCircle × ball (0:Plane) W => (p.2:Plane)) hb)
  exact Prod.ext hz (Prod.ext hw ht)

theorem positivePortRay_injective : Injective (positivePortRay sign k W R hscope hR hRW hsmall) := by
  intro p q he
  apply (sourceRetiming sign k R hR hsmall).injective
  apply oldCoordinateRay_injective sign k W R hscope hRW
  rw [←positivePortRay_retiming,←positivePortRay_retiming]
  exact he

/-- Every old positive ray over every NONZERO point of the original expanded
normal disk is supplied, with no surjectivity or successful-ray hypothesis. -/
theorem positivePortRay_cover (p : OldPositiveCoordinates R) :
    ∃ q : PositiveCoordinates,
      positivePortRay sign k W R hscope hR hRW hsmall q =
        oldCoordinateRay sign k W R hscope hRW p := by
  refine ⟨(sourceRetiming sign k R hR hsmall).symm p,?_⟩
  rw [positivePortRay_retiming,(sourceRetiming sign k R hR hsmall).apply_symm_apply]

theorem positivePortRay_range : range (positivePortRay sign k W R hscope hR hRW hsmall) =
    range (oldCoordinateRay sign k W R hscope hRW) := by
  apply Set.Subset.antisymm
  · rintro y ⟨p,rfl⟩
    exact ⟨sourceRetiming sign k R hR hsmall p,(positivePortRay_retiming sign k W R hscope hR hRW hsmall p).symm⟩
  · rintro y ⟨p,rfl⟩
    exact positivePortRay_cover sign k W R hscope hR hRW hsmall p

#print axioms positivePortRay_injective
#print axioms positivePortRay_cover
end Poincare4D.ActualOriginalPortRay
