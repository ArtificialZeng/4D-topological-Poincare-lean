import CanonicalLiteralDiffeomorph

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCriticalClosedTubeSeam
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualSmoothMorseNormalProducts ActualGlobalCriticalSurgeryComplement
open ActualLiteralCriticalTubeComplements ActualSmoothLiteralCriticalComplement
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  (Dq : MorseChart 5 2 two_le_five c fiveModel g)

def seamRadius (ρ : ℝ) : ℝ := 2*ρ/3

def seamBeltRadius (ρ : ℝ) : ℝ := Real.sqrt ((seamRadius ρ)^2+handleHeight Dq/2)

theorem seamBeltRadius_sq : (seamBeltRadius Dq ρ)^2=(seamRadius ρ)^2+handleHeight Dq/2 :=
  Real.sq_sqrt (by positivity [attachingHeight_pos Dq])

theorem seamBeltRadius_pos : 0<seamBeltRadius Dq ρ :=
  Real.sqrt_pos.mpr (by positivity [attachingHeight_pos Dq])

/-- Literal OPEN normal-subdisk images of the unchanged original maps. -/
def openAttachingTubeImage (s : ℝ) : Set (AttachingLevel Dq) :=
  attachingTubeMap Dq '' {w : AttachingTubeDomain Dq | ‖w.1.val‖<s}

def openBeltTubeImage (s : ℝ) : Set (BeltLevel Dq) :=
  beltTubeMap Dq '' {w : BeltTubeDomain Dq | ‖w.1.val‖<s}

theorem openAttachingTubeImage_eq (s : ℝ) : openAttachingTubeImage Dq s=
    {x : AttachingLevel Dq | x∈attachingTubeSet Dq ∧
      ‖posPart two_le_five (Dq.χ.symm x.val)‖<s} := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨attachingTubeMap_mem Dq w,by rw [attachingTubeMap_pos];exact hw⟩
  · rintro ⟨ht,hn⟩
    let z : attachingTubeSet Dq := ⟨x,ht⟩
    refine ⟨attachingTubeInverse Dq z,hn,?_⟩
    exact congrArg (fun z : attachingTubeSet Dq=>z.val) (attachingTube_right_inv Dq z)

theorem openBeltTubeImage_eq (s : ℝ) : openBeltTubeImage Dq s=
    {x : BeltLevel Dq | x∈beltTubeSet Dq ∧
      ‖negPart two_le_five (Dq.χ.symm x.val)‖<s} := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨beltTubeMap_mem Dq w,by rw [beltTubeMap_neg];exact hw⟩
  · rintro ⟨ht,hn⟩
    let z : beltTubeSet Dq := ⟨x,ht⟩
    refine ⟨beltTubeInverse Dq z,hn,?_⟩
    exact congrArg (fun z : beltTubeSet Dq=>z.val) (beltTube_right_inv Dq z)

theorem isOpen_openAttachingTubeImage (s : ℝ) : IsOpen (openAttachingTubeImage Dq s) := by
  rw [openAttachingTubeImage_eq]
  have hc : ContinuousOn (fun x : AttachingLevel Dq=>Dq.χ.symm x.val) (attachingTubeSet Dq) :=
    Dq.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hx=>hx.1)
  exact hc.isOpen_inter_preimage (isOpen_attachingTubeSet Dq)
    (isOpen_lt ((continuous_posPart two_le_five).norm) continuous_const)

theorem isOpen_openBeltTubeImage (s : ℝ) : IsOpen (openBeltTubeImage Dq s) := by
  rw [openBeltTubeImage_eq]
  have hc : ContinuousOn (fun x : BeltLevel Dq=>Dq.χ.symm x.val) (beltTubeSet Dq) :=
    Dq.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hx=>hx.1)
  exact hc.isOpen_inter_preimage (isOpen_beltTubeSet Dq)
    (isOpen_lt ((continuous_negPart two_le_five).norm) continuous_const)

def incomingSeamComplement : Set (FullLevel U g (c-handleHeight Dq)) :=
  (openAttachingTubeImage Dq (seamRadius ρ))ᶜ

def outgoingSeamComplement : Set (FullLevel U g (c+handleHeight Dq/2)) :=
  upperLevelToBelt Dq ⁻¹' (openBeltTubeImage Dq (seamBeltRadius Dq ρ))ᶜ

theorem isClosed_incomingSeamComplement : IsClosed (incomingSeamComplement Dq (ρ:=ρ)) :=
  (isOpen_openAttachingTubeImage Dq (seamRadius ρ)).isClosed_compl

theorem isClosed_outgoingSeamComplement : IsClosed (outgoingSeamComplement Dq (ρ:=ρ)) :=
  (isOpen_openBeltTubeImage Dq (seamBeltRadius Dq ρ)).isClosed_compl.preimage
    (upperLevelToBelt Dq).continuous

variable {Dq} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
include hρ hρr

theorem seamRadius_order : 0<ρ/2 ∧ ρ/2<seamRadius ρ ∧ seamRadius ρ<ρ ∧ seamRadius ρ<handleRadius Dq := by
  dsimp [seamRadius]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem seamBeltRadius_lt_handleRadius : seamBeltRadius Dq ρ<handleRadius Dq := by
  have hs := seamBeltRadius_sq Dq (ρ:=ρ)
  have hr := beltNormalRadius_pos Dq
  have hρsq : ρ^2<(handleRadius Dq)^2 := by nlinarith
  dsimp [seamRadius] at hs
  nlinarith [seamBeltRadius_pos Dq (ρ:=ρ),handleHeight_eq_radius_sq Dq]

theorem seamBeltRadius_gt_old : outgoingTubeRadius Dq ρ<seamBeltRadius Dq ρ := by
  have hτ := seamRadius_order hρ hρr
  nlinarith [seamBeltRadius_sq Dq (ρ:=ρ),outgoingTubeRadius_sq Dq (ρ:=ρ),
    seamBeltRadius_pos Dq (ρ:=ρ),outgoingTubeRadius_pos Dq (ρ:=ρ)]

/-- The entire larger CLOSED attaching tube is still inside the SAME rb. -/
theorem closedSeamAttaching_subset_barrier (x : AttachingLevel Dq)
    (hx : x∈closedAttachingTubeImage Dq (seamRadius ρ)) :
    x.val∈closedChartBall Dq (barrierRadius Dq ρ) := by
  obtain ⟨w,hw,rfl⟩ := hx
  change ‖w.1.val‖≤ seamRadius ρ at hw
  have hτ := seamRadius_order hρ hρr
  have hwsq : ‖w.1.val‖^2≤(seamRadius ρ)^2 := by nlinarith [norm_nonneg w.1.val]
  have hn := attachingTubeMap_norm_sq Dq w
  have hr : morseNorm 5 (Dq.χ.symm (attachingTubeMap Dq w).val)<barrierRadius Dq ρ := by
    dsimp [seamRadius] at hwsq
    nlinarith [barrierRadius_sq Dq ρ,barrierRadius_pos Dq ρ,sq_pos_of_pos hρ,
      show 0≤morseNorm 5 (Dq.χ.symm (attachingTubeMap Dq w).val) from norm_nonneg _]
  rw [closedChartBall_eq_inverse Dq (barrierRadius_lt_chart_radii Dq hρ hρr).1.le]
  exact ⟨(attachingTubeMap_mem Dq w).1,hr.le⟩

/-- The target larger CLOSED tube has the same total-norm bound 2h+2tau². -/
theorem closedSeamBelt_subset_barrier (y : BeltLevel Dq)
    (hy : y∈closedBeltTubeImage Dq (seamBeltRadius Dq ρ)) :
    y.val∈closedChartBall Dq (barrierRadius Dq ρ) := by
  obtain ⟨w,hw,rfl⟩ := hy
  change ‖w.1.val‖≤ seamBeltRadius Dq ρ at hw
  have hwsq : ‖w.1.val‖^2≤(seamBeltRadius Dq ρ)^2 := by
    nlinarith [norm_nonneg w.1.val,seamBeltRadius_pos Dq (ρ:=ρ)]
  have hn := beltTubeMap_norm_sq Dq w
  have hs := seamBeltRadius_sq Dq (ρ:=ρ)
  have hr : morseNorm 5 (Dq.χ.symm (beltTubeMap Dq w).val)<barrierRadius Dq ρ := by
    dsimp [seamRadius] at hs
    nlinarith [barrierRadius_sq Dq ρ,barrierRadius_pos Dq ρ,sq_pos_of_pos hρ,
      show 0≤morseNorm 5 (Dq.χ.symm (beltTubeMap Dq w).val) from norm_nonneg _]
  rw [closedChartBall_eq_inverse Dq (barrierRadius_lt_chart_radii Dq hρ hρr).1.le]
  exact ⟨(beltTubeMap_mem Dq w).1,hr.le⟩

def attachingSeamParameter (u : CellBoundary 3) (v : CellBoundary 2) : AttachingTubeDomain Dq :=
  (⟨(seamRadius ρ) • u.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (lt_trans (seamRadius_order hρ hρr).1
      (seamRadius_order hρ hρr).2.1),u.property,mul_one]
    exact (seamRadius_order hρ hρr).2.2.2⟩,v)

def beltSeamParameter (u : CellBoundary 3) (v : CellBoundary 2) : BeltTubeDomain Dq :=
  (⟨(seamBeltRadius Dq ρ) • v.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (seamBeltRadius_pos Dq (ρ:=ρ)),v.property,mul_one]
    exact seamBeltRadius_lt_handleRadius hρ hρr⟩,u)

theorem attachingSeamParameter_norm (u : CellBoundary 3) (v : CellBoundary 2) :
    ‖(attachingSeamParameter hρ hρr u v).1.val‖=seamRadius ρ := by
  change ‖(seamRadius ρ) • u.val‖=seamRadius ρ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (lt_trans (seamRadius_order hρ hρr).1
    (seamRadius_order hρ hρr).2.1),u.property,mul_one]

theorem beltSeamParameter_norm (u : CellBoundary 3) (v : CellBoundary 2) :
    ‖(beltSeamParameter hρ hρr u v).1.val‖=seamBeltRadius Dq ρ := by
  change ‖(seamBeltRadius Dq ρ) • v.val‖=seamBeltRadius Dq ρ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (seamBeltRadius_pos Dq (ρ:=ρ)),v.property,mul_one]

omit hρ hρr in
/-- Every point of the whole original attaching parameter boundary is
retained in the complement of the OPEN larger tube. -/
theorem attaching_boundary_mem_closedComplement (w : AttachingTubeDomain Dq)
    (hw : ‖w.1.val‖=seamRadius ρ) :
    attachingTubeMap Dq w∈incomingSeamComplement Dq (ρ:=ρ) := by
  intro hn
  rw [openAttachingTubeImage_eq] at hn
  have hc := hn.2
  rw [attachingTubeMap_pos,hw] at hc
  exact lt_irrefl _ hc

omit hρ hρr in
theorem belt_boundary_mem_closedComplement (w : BeltTubeDomain Dq)
    (hw : ‖w.1.val‖=seamBeltRadius Dq ρ) :
    (upperLevelToBelt Dq).symm (beltTubeMap Dq w)∈outgoingSeamComplement Dq (ρ:=ρ) := by
  change upperLevelToBelt Dq ((upperLevelToBelt Dq).symm _)∉openBeltTubeImage Dq _
  rw [Homeomorph.apply_symm_apply]
  intro hn
  rw [openBeltTubeImage_eq] at hn
  have hc := hn.2
  rw [beltTubeMap_neg,hw] at hc
  exact lt_irrefl _ hc

def attachingSeamPoint (u : CellBoundary 3) (v : CellBoundary 2) : incomingSeamComplement Dq (ρ:=ρ) :=
  ⟨attachingTubeMap Dq (attachingSeamParameter hρ hρr u v),
    attaching_boundary_mem_closedComplement _ (attachingSeamParameter_norm hρ hρr u v)⟩

/-- The whole target boundary is retained, with only the proved upper
height identity changing its level equality proof. -/
def beltSeamPoint (u : CellBoundary 3) (v : CellBoundary 2) : outgoingSeamComplement Dq (ρ:=ρ) :=
  ⟨(upperLevelToBelt Dq).symm (beltTubeMap Dq (beltSeamParameter hρ hρr u v)),
    belt_boundary_mem_closedComplement _ (beltSeamParameter_norm hρ hρr u v)⟩

theorem attachingSeamPoint_local (u : CellBoundary 3) (v : CellBoundary 2) :
    (attachingSeamPoint hρ hρr u v).val∈incomingLocal Dq (ρ:=ρ) := by
  have hb := closedSeamAttaching_subset_barrier hρ hρr
    (attachingTubeMap Dq (attachingSeamParameter hρ hρr u v))
    ⟨attachingSeamParameter hρ hρr u v,(attachingSeamParameter_norm hρ hρr u v).le,rfl⟩
  rw [closedChartBall_eq_inverse Dq (barrierRadius_lt_chart_radii Dq hρ hρr).1.le] at hb
  rw [incomingLocal_eq]
  refine ⟨hb.1,?_,?_,hb.2.trans_lt (shellRadii_order Dq hρ hρr).2.2.1⟩
  · change (ρ/2)^2<‖posPart two_le_five
      (Dq.χ.symm (attachingTubeMap Dq (attachingSeamParameter hρ hρr u v)).val)‖^2
    rw [attachingTubeMap_pos,attachingSeamParameter_norm]
    have ht := seamRadius_order hρ hρr
    nlinarith
  · have hL := hb.2.trans_lt (barrierRadius_bounds Dq hρ hρr).2.2
    change morseNorm 5 (Dq.χ.symm (attachingTubeMap Dq (attachingSeamParameter hρ hρr u v)).val)^2<_
    nlinarith [show 0≤morseNorm 5 (Dq.χ.symm
      (attachingTubeMap Dq (attachingSeamParameter hρ hρr u v)).val) from norm_nonneg _,chartComplementRadius_pos Dq]

omit [ChartedSpace Euclidean4 P] hρ hρr in
theorem direction_smul_unit {k : ℕ} {s : ℝ} (hs : 0<s) (u : CellBoundary k) :
    direction (s • u.val)=u.val := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos hs,u.property,mul_one,
    smul_smul,inv_mul_cancel₀ hs.ne',one_smul]

/-- Exact original model seam: the unit positive/negative directions are
preserved, and the target normal radius is forced by the asymmetric levels. -/
theorem model_forward_seam (u : CellBoundary 3) (v : CellBoundary 2) :
    splitRecombine two_le_five (forward (handleHeight Dq)
      (splitCoordinates two_le_five (attachingModelPoint two_le_five
        (attachingNormalScale Dq) ((seamRadius ρ) • u.val) v)))=
      beltModelPoint two_le_five (handleRadius Dq) ((seamBeltRadius Dq ρ) • v.val) u := by
  have ht : 0<seamRadius ρ := lt_trans (seamRadius_order hρ hρr).1 (seamRadius_order hρ hρr).2.1
  have hn : ‖(seamRadius ρ) • u.val‖=seamRadius ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,u.property,mul_one]
  have hg : ‖(seamBeltRadius Dq ρ) • v.val‖=seamBeltRadius Dq ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (seamBeltRadius_pos Dq (ρ:=ρ)),v.property,mul_one]
  have hs : 0<Real.sqrt ((attachingNormalScale Dq)^2+(seamRadius ρ)^2) := by
    have hp := attachingNormalScale_pos Dq
    positivity
  simp only [splitCoordinates,attachingModelPoint_negative,attachingModelPoint_positive,
    forward,splitRecombine,beltModelPoint,hn,hg]
  rw [direction_smul_unit hs v,direction_smul_unit ht u]
  have he : (seamRadius ρ)^2+3*handleHeight Dq/2=
      (handleRadius Dq)^2+(seamBeltRadius Dq ρ)^2 := by
    rw [seamBeltRadius_sq,←handleHeight_eq_radius_sq Dq]
    ring
  rw [he]
  rfl

omit hρ hρr in
theorem openAttaching_mem_iff_normal {x : AttachingLevel Dq} {s : ℝ}
    (hχ : x.val∈Dq.χ.target)
    (hL : morseNorm 5 (Dq.χ.symm x.val)<chartComplementRadius Dq)
    (hs : s<handleRadius Dq) :
    x∈openAttachingTubeImage Dq s ↔ ‖posPart two_le_five (Dq.χ.symm x.val)‖<s := by
  rw [openAttachingTubeImage_eq]
  exact ⟨fun h=>h.2,fun hn=>⟨⟨hχ,hL,hn.trans hs⟩,hn⟩⟩

omit hρ hρr in
theorem openBelt_mem_iff_normal {x : BeltLevel Dq} {s : ℝ}
    (hχ : x.val∈Dq.χ.target)
    (hL : morseNorm 5 (Dq.χ.symm x.val)<chartComplementRadius Dq)
    (hs : s<handleRadius Dq) :
    x∈openBeltTubeImage Dq s ↔ ‖negPart two_le_five (Dq.χ.symm x.val)‖<s := by
  rw [openBeltTubeImage_eq]
  exact ⟨fun h=>h.2,fun hn=>⟨⟨hχ,hL,hn.trans hs⟩,hn⟩⟩

/-- Exact open-tube membership on the true local complement, in both
directions. The derived target radius has squared value tau²+h/2. -/
theorem local_openTube_iff (x : incomingActualRegion Dq (ρ/2)) :
    x.val∈openAttachingTubeImage Dq (seamRadius ρ) ↔
      (actualMorseComplementHomeomorph Dq (ρ/2) x).val∈
        openBeltTubeImage Dq (seamBeltRadius Dq ρ) := by
  have hi := (Set.ext_iff.mp (incomingActualRegion_eq Dq (ρ/2)) x.val).mp x.property
  have ho := (Set.ext_iff.mp (outgoingActualRegion_eq Dq (ρ/2))
    (actualMorseComplementHomeomorph Dq (ρ/2) x).val).mp
      (actualMorseComplementHomeomorph Dq (ρ/2) x).property
  rw [openAttaching_mem_iff_normal hi.1 (morseNorm_lt_complementRadius Dq hi.2.2)
      (seamRadius_order hρ hρr).2.2.2,
    openBelt_mem_iff_normal ho.1 (morseNorm_lt_complementRadius Dq ho.2.2)
      (seamBeltRadius_lt_handleRadius hρ hρr)]
  have hc := actualMorseComplement_normal_cutoff Dq (ρ/2) x
  have ht := seamRadius_order hρ hρr
  have hg := seamBeltRadius_pos Dq (ρ:=ρ)
  have hs := seamBeltRadius_sq Dq (ρ:=ρ)
  constructor <;> intro hn <;> nlinarith [norm_nonneg (posPart two_le_five (Dq.χ.symm x.val.val)),
    norm_nonneg (negPart two_le_five
      (Dq.χ.symm (actualMorseComplementHomeomorph Dq (ρ/2) x).val.val))]

variable [T2Space P]

theorem incomingSeam_subset_literal : incomingSeamComplement Dq (ρ:=ρ) ⊆
    (incomingLiteralOpen hρ hρr : Set _) := by
  intro x hx hc
  apply hx
  obtain ⟨w,hw,rfl⟩ := hc
  exact ⟨w,lt_of_le_of_lt hw (seamRadius_order hρ hρr).2.1,rfl⟩

theorem outgoingSeam_subset_literal : outgoingSeamComplement Dq (ρ:=ρ) ⊆
    (outgoingLiteralOpen hρ hρr : Set _) := by
  intro y hy hc
  apply hy
  obtain ⟨w,hw,he⟩ := hc
  exact ⟨w,lt_of_le_of_lt hw (seamBeltRadius_gt_old hρ hρr),he⟩

end Poincare4D.ActualCriticalClosedTubeSeam
