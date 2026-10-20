import SmoothNormalInverseCoordinates

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts
open ActualMorseLevelSpheres ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {c : ℝ}

section Belt
variable (D : MorseChart 5 2 two_le_five c fiveModel g)

/-- Same independently specified original geometric region, as an open subset. -/
def beltTubeOpen : Opens (BeltLevel D) := ⟨beltTubeSet D,isOpen_beltTubeSet D⟩

/-- Same exact old inverse with its explicit canonical-product codomain. -/
def beltTubeInverseOnOpen (z : beltTubeOpen U g D) : NormalSphereProduct (handleRadius D) :=
  beltTubeInverse D z

variable
  (hrI : ∀w : FullLevel U g (c+(handleRadius D)^2/2), nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀p : P, g (bottom (U:Set P) p)=c+(handleRadius D)^2/2 →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p)
  (hrT : ∀p : U, g (top (U:Set P) p)=c+(handleRadius D)^2/2 →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p)

/-- Actual old inverse chart is smooth on the full genuine tube region. -/
theorem beltTube_inverseChart_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,MorseModel 5) ∞
      (fun z : beltTubeOpen U g D => D.χ.symm z.val.val) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
  have hincl := actualFullLevel_native_inclusion_smooth U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
  have hval : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun z : beltTubeOpen U g D => z.val.val) :=
    hincl.comp (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=beltTubeOpen U g D))
  have hsymm : ContMDiffOn nativeModel 𝓘(ℝ,MorseModel 5) ∞ D.χ.symm
      (D.χ '' ball (0:MorseModel 5) D.smoothRadius) :=
    (fiveCoordinates.contMDiffOn_transContinuousLinearEquiv_left (I:=nativeModel)).mp D.symm_contMDiffOn
  have hmaps (z : beltTubeOpen U g D) : z.val.val∈D.χ '' ball (0:MorseModel 5) D.smoothRadius := by
    refine ⟨D.χ.symm z.val.val,?_,D.χ.right_inv z.property.1⟩
    rw [mem_ball,dist_zero_right]
    apply (supNorm_le_morseNorm _).trans_lt
    exact z.property.2.1.trans_le
      ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_right _ _))
  exact contMDiffOn_univ.mp (hsymm.comp hval.contMDiffOn (fun z _=>hmaps z))

/-- True projection/normalized-direction inverse is smooth into the canonical old product. -/
theorem actual_indexTwo_beltTubeInverse_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
    ContMDiff (𝓡∂ 4) NormalProductModel ∞
      (beltTubeInverseOnOpen U g D) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
  let _ : IsManifold (𝓡∂ 4) ∞ (BeltLevel D) :=
    actualFullLevel_isManifold U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
  have hchi := beltTube_inverseChart_smooth U g hg D hrI hrB hrT
  have hcoords := (contDiff_beltModelCoordinates (beltNormalRadius_pos D)).contMDiff.comp hchi
  have hfirst : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E2) ∞
      (fun z : beltTubeOpen U g D => (beltModelCoordinates two_le_five (handleRadius D) (D.χ.symm z.val.val)).1) :=
    (ContinuousLinearMap.fst ℝ E2 E3).contMDiff.comp hcoords
  have hsecond : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E3) ∞
      (fun z : beltTubeOpen U g D => (beltModelCoordinates two_le_five (handleRadius D) (D.χ.symm z.val.val)).2) :=
    (ContinuousLinearMap.snd ℝ E2 E3).contMDiff.comp hcoords
  have hb := normalBall_factor_smooth (handleRadius D) _ hfirst (fun z=>z.property.2.2)
  have hs := cellBoundary3_factor_smooth _ hsecond (fun z=>beltTubeSet_direction_norm D z)
  have hpair := hb.prodMk hs
  exact hpair

/-- The existing exact original product homeomorphism is now a genuine C∞ diffeomorphism. -/
def actualIndexTwoBeltTubeDiffeomorph :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
    NormalSphereProduct (handleRadius D) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ beltTubeOpen U g D := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
  refine { toEquiv := (beltTubeHomeomorph D).toEquiv
           contMDiff_toFun := ?_
           contMDiff_invFun := by
             change ContMDiff (𝓡∂ 4) NormalProductModel ∞ (beltTubeInverseOnOpen U g D)
             exact actual_indexTwo_beltTubeInverse_smooth U g hg D hrI hrB hrT }
  exact (ContMDiff.subtypeVal_comp_iff (beltTubeOpen U g D)
    (fun w : NormalSphereProduct (handleRadius D)=>beltTubeMapToSet D w)).mp
      (actual_indexTwo_beltTube_smooth U g hg D hrI hrB hrT)
end Belt

section Attaching
variable (D : MorseChart 5 3 three_le_five c fiveModel g)

/-- Same independently specified original geometric region, as an open subset. -/
def attachingTubeOpen : Opens (AttachingLevel D) := ⟨attachingTubeSet D,isOpen_attachingTubeSet D⟩

/-- Same exact old inverse with its explicit canonical-product codomain. -/
def attachingTubeInverseOnOpen (z : attachingTubeOpen U g D) : NormalSphereProduct (handleRadius D) :=
  attachingTubeInverse D z

variable
  (hrI : ∀w : FullLevel U g (c-handleHeight D), nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀p : P, g (bottom (U:Set P) p)=c-handleHeight D →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p)
  (hrT : ∀p : U, g (top (U:Set P) p)=c-handleHeight D →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p)

/-- Actual old inverse chart is smooth on the full genuine tube region. -/
theorem attachingTube_inverseChart_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,MorseModel 5) ∞
      (fun z : attachingTubeOpen U g D => D.χ.symm z.val.val) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  have hincl := actualFullLevel_native_inclusion_smooth U g hg (c-handleHeight D) hrI hrB hrT
  have hval : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun z : attachingTubeOpen U g D => z.val.val) :=
    hincl.comp (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=attachingTubeOpen U g D))
  have hsymm : ContMDiffOn nativeModel 𝓘(ℝ,MorseModel 5) ∞ D.χ.symm
      (D.χ '' ball (0:MorseModel 5) D.smoothRadius) :=
    (fiveCoordinates.contMDiffOn_transContinuousLinearEquiv_left (I:=nativeModel)).mp D.symm_contMDiffOn
  have hmaps (z : attachingTubeOpen U g D) : z.val.val∈D.χ '' ball (0:MorseModel 5) D.smoothRadius := by
    refine ⟨D.χ.symm z.val.val,?_,D.χ.right_inv z.property.1⟩
    rw [mem_ball,dist_zero_right]
    apply (supNorm_le_morseNorm _).trans_lt
    exact z.property.2.1.trans_le
      ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_right _ _))
  exact contMDiffOn_univ.mp (hsymm.comp hval.contMDiffOn (fun z _=>hmaps z))

/-- True projection/normalized-direction inverse is smooth into the canonical old product. -/
theorem actual_indexThree_attachingTubeInverse_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    ContMDiff (𝓡∂ 4) NormalProductModel ∞
      (attachingTubeInverseOnOpen U g D) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  let _ : IsManifold (𝓡∂ 4) ∞ (AttachingLevel D) :=
    actualFullLevel_isManifold U g hg (c-handleHeight D) hrI hrB hrT
  have hchi := attachingTube_inverseChart_smooth U g hg D hrI hrB hrT
  have hcoords := (contDiff_attachingModelCoordinates (attachingNormalScale_pos D)).contMDiff.comp hchi
  have hfirst : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E2) ∞
      (fun z : attachingTubeOpen U g D => (attachingModelCoordinates three_le_five (attachingNormalScale D) (D.χ.symm z.val.val)).1) :=
    (ContinuousLinearMap.fst ℝ E2 E3).contMDiff.comp hcoords
  have hsecond : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E3) ∞
      (fun z : attachingTubeOpen U g D => (attachingModelCoordinates three_le_five (attachingNormalScale D) (D.χ.symm z.val.val)).2) :=
    (ContinuousLinearMap.snd ℝ E2 E3).contMDiff.comp hcoords
  have hb := normalBall_factor_smooth (handleRadius D) _ hfirst (fun z=>z.property.2.2)
  have hs := cellBoundary3_factor_smooth _ hsecond (fun z=>attachingTubeSet_direction_norm D z)
  have hpair := hb.prodMk hs
  exact hpair

/-- The existing exact original product homeomorphism is now a genuine C∞ diffeomorphism. -/
def actualIndexThreeAttachingTubeDiffeomorph :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    NormalSphereProduct (handleRadius D) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ attachingTubeOpen U g D := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  refine { toEquiv := (attachingTubeHomeomorph D).toEquiv
           contMDiff_toFun := ?_
           contMDiff_invFun := by
             change ContMDiff (𝓡∂ 4) NormalProductModel ∞ (attachingTubeInverseOnOpen U g D)
             exact actual_indexThree_attachingTubeInverse_smooth U g hg D hrI hrB hrT }
  exact (ContMDiff.subtypeVal_comp_iff (attachingTubeOpen U g D)
    (fun w : NormalSphereProduct (handleRadius D)=>attachingTubeMapToSet D w)).mp
      (actual_indexThree_attachingTube_smooth U g hg D hrI hrB hrT)
end Attaching

end Poincare4D.ActualSmoothMorseNormalProducts
