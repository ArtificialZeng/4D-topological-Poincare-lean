import CriticalClosedSeam
import DifferentialGeometry.Topology.Attachment.Union

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualUpperSurgeryAdjunction
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualSmoothMorseNormalProducts
open ActualLiteralCriticalTubeComplements ActualSmoothLiteralCriticalComplement
open ActualCriticalClosedTubeSeam ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  (Dq : MorseChart 5 2 two_le_five c fiveModel g)

abbrev ClosedBeltDisk := {z : EuclideanSpace ℝ (Fin 2) // ‖z‖≤ seamBeltRadius Dq ρ}
abbrev ClosedBeltBlock := ClosedBeltDisk Dq (ρ:=ρ) × CellBoundary 3
abbrev SurgerySeam := CellBoundary 3 × CellBoundary 2

instance closedBeltDisk_compact : CompactSpace (ClosedBeltDisk Dq (ρ:=ρ)) := by
  have hc : IsCompact ({z : EuclideanSpace ℝ (Fin 2) | ‖z‖≤ seamBeltRadius Dq ρ} : Set _) := by
    have he : {z : EuclideanSpace ℝ (Fin 2) | ‖z‖≤ seamBeltRadius Dq ρ}=
        Metric.closedBall 0 (seamBeltRadius Dq ρ) := by
      ext z
      simp only [Set.mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right]
    rw [he]
    exact isCompact_closedBall (x:=(0:EuclideanSpace ℝ (Fin 2))) (r:=seamBeltRadius Dq ρ)
  exact isCompact_iff_compactSpace.mp hc

instance closedBeltBlock_compact : CompactSpace (ClosedBeltBlock Dq (ρ:=ρ)) := inferInstance

/-- The original target seam inclusion into the genuine closed belt block. -/
def beltBoundaryInclusion (w : SurgerySeam) : ClosedBeltBlock Dq (ρ:=ρ) :=
  (⟨(seamBeltRadius Dq ρ) • w.2.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (seamBeltRadius_pos Dq (ρ:=ρ)),w.2.property,mul_one]⟩,w.1)

theorem continuous_beltBoundaryInclusion : Continuous (beltBoundaryInclusion Dq (ρ:=ρ)) := by
  unfold beltBoundaryInclusion
  fun_prop

theorem beltBoundaryInclusion_injective : Injective (beltBoundaryInclusion Dq (ρ:=ρ)) := by
  intro a b he
  apply Prod.ext
  · exact congrArg Prod.snd he
  · apply Subtype.ext
    have hv := congrArg (fun w : ClosedBeltBlock Dq (ρ:=ρ)=>
      (seamBeltRadius Dq ρ)⁻¹ • w.1.val) he
    simpa only [beltBoundaryInclusion,smul_smul,
      inv_mul_cancel₀ (seamBeltRadius_pos Dq (ρ:=ρ)).ne',one_smul] using hv

theorem beltBoundaryInclusion_range (w : ClosedBeltBlock Dq (ρ:=ρ)) :
    w∈range (beltBoundaryInclusion Dq (ρ:=ρ)) ↔ ‖w.1.val‖=seamBeltRadius Dq ρ := by
  constructor
  · rintro ⟨a,rfl⟩
    change ‖(seamBeltRadius Dq ρ) • a.2.val‖=seamBeltRadius Dq ρ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (seamBeltRadius_pos Dq (ρ:=ρ)),a.2.property,mul_one]
  · intro hn
    let v : CellBoundary 2 := ⟨(seamBeltRadius Dq ρ)⁻¹ • w.1.val,by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,
        abs_of_pos (seamBeltRadius_pos Dq (ρ:=ρ)),hn,
        inv_mul_cancel₀ (seamBeltRadius_pos Dq (ρ:=ρ)).ne']⟩
    refine ⟨(w.2,v),?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change (seamBeltRadius Dq ρ) • ((seamBeltRadius Dq ρ)⁻¹ • w.1.val)=w.1.val
      rw [smul_smul,mul_inv_cancel₀ (seamBeltRadius_pos Dq (ρ:=ρ)).ne',one_smul]
    · rfl

variable {Dq} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)

/-- The entire genuine CLOSED block lies in the original OPEN tube domain,
because the derived gamma is strictly below the unchanged original r. -/
def closedBeltBlockToTube (w : ClosedBeltBlock Dq (ρ:=ρ)) : BeltTubeDomain Dq :=
  (⟨w.1.val,w.1.property.trans_lt (seamBeltRadius_lt_handleRadius hρ hρr)⟩,w.2)

def closedBeltBlockMap (w : ClosedBeltBlock Dq (ρ:=ρ)) :
    FullLevel U g (c+handleHeight Dq/2) :=
  (upperLevelToBelt Dq).symm (beltTubeMap Dq (closedBeltBlockToTube hρ hρr w))

theorem continuous_closedBeltBlockToTube : Continuous (closedBeltBlockToTube hρ hρr) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

theorem continuous_closedBeltBlockMap : Continuous (closedBeltBlockMap hρ hρr) :=
  (upperLevelToBelt Dq).symm.continuous.comp
    ((continuous_subtype_val.comp (continuous_beltTubeMapToSet Dq)).comp
      (continuous_closedBeltBlockToTube hρ hρr))

theorem closedBeltBlockMap_injective : Injective (closedBeltBlockMap hρ hρr) := by
  intro a b he
  have hb : beltTubeMap Dq (closedBeltBlockToTube hρ hρr a)=
      beltTubeMap Dq (closedBeltBlockToTube hρ hρr b) := by
    simpa only [closedBeltBlockMap,Homeomorph.apply_symm_apply] using congrArg (upperLevelToBelt Dq) he
  have ht : closedBeltBlockToTube hρ hρr a=closedBeltBlockToTube hρ hρr b :=
    (beltTubeHomeomorph Dq).injective (Subtype.ext hb)
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun z : BeltTubeDomain Dq=>z.1.val) ht)
  · exact congrArg (fun z : BeltTubeDomain Dq=>z.2) ht

/-- Exact range of the entire original closed block, with no image equality
or altered chart truncation as input. -/
theorem closedBeltBlockMap_range : range (closedBeltBlockMap hρ hρr)=
    upperLevelToBelt Dq ⁻¹' closedBeltTubeImage Dq (seamBeltRadius Dq ρ) := by
  ext y
  constructor
  · rintro ⟨w,rfl⟩
    change upperLevelToBelt Dq ((upperLevelToBelt Dq).symm _)∈closedBeltTubeImage Dq _
    rw [Homeomorph.apply_symm_apply]
    exact ⟨closedBeltBlockToTube hρ hρr w,w.1.property,rfl⟩
  · intro hy
    obtain ⟨w,hw,he⟩ := hy
    let z : ClosedBeltBlock Dq (ρ:=ρ) := (⟨w.1.val,hw⟩,w.2)
    refine ⟨z,?_⟩
    apply (upperLevelToBelt Dq).injective
    change beltTubeMap Dq (closedBeltBlockToTube hρ hρr z)=upperLevelToBelt Dq y
    exact he

/-- Literal closed complement plus the ENTIRE closed original belt block
covers the whole original upper full level, including both interiors. -/
theorem wholeUpper_cover : outgoingSeamComplement Dq (ρ:=ρ) ∪
    range (closedBeltBlockMap hρ hρr)=univ := by
  apply eq_univ_of_forall
  intro y
  by_cases hc : y∈outgoingSeamComplement Dq (ρ:=ρ)
  · exact Or.inl hc
  · have ho : upperLevelToBelt Dq y∈openBeltTubeImage Dq (seamBeltRadius Dq ρ) := by
      simpa only [outgoingSeamComplement,mem_preimage,mem_compl_iff,not_not] using hc
    obtain ⟨w,hw,he⟩ := ho
    change ‖w.1.val‖<seamBeltRadius Dq ρ at hw
    apply Or.inr
    rw [closedBeltBlockMap_range hρ hρr]
    exact ⟨w,hw.le,he⟩

theorem closedBeltBlockMap_boundary_iff (w : ClosedBeltBlock Dq (ρ:=ρ)) :
    closedBeltBlockMap hρ hρr w∈outgoingSeamComplement Dq (ρ:=ρ) ↔
      ‖w.1.val‖=seamBeltRadius Dq ρ := by
  have hm : beltTubeMap Dq (closedBeltBlockToTube hρ hρr w)∈
      openBeltTubeImage Dq (seamBeltRadius Dq ρ) ↔ ‖w.1.val‖<seamBeltRadius Dq ρ := by
    rw [openBeltTubeImage_eq]
    change (_ ∧ _) ↔ _
    rw [beltTubeMap_neg]
    exact and_iff_right (beltTubeMap_mem Dq (closedBeltBlockToTube hρ hρr w))
  change upperLevelToBelt Dq ((upperLevelToBelt Dq).symm _)∉openBeltTubeImage Dq _ ↔ _
  rw [Homeomorph.apply_symm_apply,hm]
  exact ⟨fun hn=>le_antisymm w.1.property (le_of_not_gt hn),fun he=>by rw [he];exact lt_irrefl _⟩

theorem closedBeltBlockMap_meets_complement (w : ClosedBeltBlock Dq (ρ:=ρ)) :
    closedBeltBlockMap hρ hρr w∈outgoingSeamComplement Dq (ρ:=ρ) →
      w∈range (beltBoundaryInclusion Dq (ρ:=ρ)) :=
  fun hw=>(beltBoundaryInclusion_range Dq w).mpr ((closedBeltBlockMap_boundary_iff hρ hρr w).mp hw)

theorem wholeUpper_intersection : outgoingSeamComplement Dq (ρ:=ρ) ∩
    range (closedBeltBlockMap hρ hρr)=
      range (closedBeltBlockMap hρ hρr ∘ beltBoundaryInclusion Dq (ρ:=ρ)) := by
  ext y
  constructor
  · rintro ⟨hy,⟨w,rfl⟩⟩
    obtain ⟨a,ha⟩ := closedBeltBlockMap_meets_complement hρ hρr w hy
    exact ⟨a,congrArg (closedBeltBlockMap hρ hρr) ha⟩
  · rintro ⟨a,rfl⟩
    refine ⟨(closedBeltBlockMap_boundary_iff hρ hρr _).mpr ?_,⟨beltBoundaryInclusion Dq a,rfl⟩⟩
    exact (beltBoundaryInclusion_range Dq _).mp ⟨a,rfl⟩

end Poincare4D.ActualUpperSurgeryAdjunction
