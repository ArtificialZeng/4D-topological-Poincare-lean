import ActualMultiChildShellHost

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function Metric
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀ parameterGauge)
open ActualDepthDesign (stdPath continuous_stdPath)
open ActualDesignDatum (childChart prototypeExterior actualInnerBoundary InnerBoundaryParameters innerPeripheralBase
  wholeInnerBoundaryParameter signedTube_mark_mem_exterior signedTube_strict_mem_interior
  parameterGauge_involutive fundamentalGroup_map_comp_apply actualInnerBoundary_pi1_injective)
open ActualDesignOpenCharts (toPair)

variable (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v))

/-- Read the filled parent exterior back into the literal signed prototype.
Outside the host, the radial clamp lands on its outer rim. -/
def filledChildShellPrototypeRead :
    C(filledChildShell T n v k,prototypeExterior (xor (T.sign n v k) true)) where
  toFun x := by
    let y : range (stdPath T n v) := ⟨x.val,x.property.1⟩
    let p := selectedRawHostRead T n v k y
    refine ⟨rawSelectedHostClamp p,?_⟩
    intro h
    by_cases hp : ‖p.2‖ ≤ 2
    · have hpre : rawSelectedHostClamp p ∈
          selectedHostPlacement T n v k ⁻¹' interior (portChildTube T n v k) := by
        rw [selectedHostPlacement_preimage_child_interior]
        exact h
      change selectedHostPlacement T n v k (rawSelectedHostClamp p) ∈
        interior (portChildTube T n v k) at hpre
      rw [selectedHostPlacement_clamp_read_of_le T n v k y hp] at hpre
      exact x.property.2 hpre
    · obtain ⟨a,he⟩ := interior_subset h
      have hn := signedTubeParam₀_strict_ambient (xor (T.sign n v k) true) a
      rw [he,rawSelectedHostClamp_norm_eq_two p (lt_of_not_ge hp)] at hn
      exact (lt_irrefl _ hn)
  continuous_toFun := (continuous_rawSelectedHostClamp.comp
    ((continuous_selectedRawHostRead T n v k).comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

def selectedHostExteriorIntoFilled :
    C(selectedHostExterior T n v k,filledChildShell T n v k) where
  toFun x := by
    refine ⟨x.val,?_⟩
    refine ⟨?_,x.property.2⟩
    obtain ⟨a,ha⟩ := x.property.1
    exact ⟨childChart (T.sign n v) k a,ha⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Restrict the ambient-to-host clamp to the complement of the selected child. -/
def retractFilledChildShellToSelectedHost :
    C(filledChildShell T n v k,selectedHostExterior T n v k) :=
  (selectedHostExteriorPlacement T n v k).comp (filledChildShellPrototypeRead T n v k)

theorem retractFilledChildShellToSelectedHost_read (x : filledChildShell T n v k) :
    (retractFilledChildShellToSelectedHost T n v k x).val =
      (selectedParentHostClamp T n v k ⟨x.val,x.property.1⟩).val :=
  rfl

theorem filledChildShellPrototypeRead_placement
    (p : prototypeExterior (xor (T.sign n v k) true)) :
    filledChildShellPrototypeRead T n v k
      (selectedHostExteriorIntoFilled T n v k (selectedHostExteriorPlacement T n v k p)) = p := by
  apply Subtype.ext
  change rawSelectedHostClamp (selectedRawHostRead T n v k
    ⟨selectedHostPlacement T n v k p.val,⟨childChart (T.sign n v) k p.val,rfl⟩⟩) = p.val
  rw [selectedRawHostRead_placement,rawSelectedHostClamp_placement]

theorem retractFilledChildShellToSelectedHost_leftInverse :
    LeftInverse (retractFilledChildShellToSelectedHost T n v k) (selectedHostExteriorIntoFilled T n v k) := by
  intro x
  obtain ⟨a,ha⟩ := x.property.1
  have hn : a ∈ prototypeExterior (xor (T.sign n v k) true) := by
    intro h
    have hpre : a ∈ selectedHostPlacement T n v k ⁻¹' interior (portChildTube T n v k) := by
      rw [selectedHostPlacement_preimage_child_interior]
      exact h
    change selectedHostPlacement T n v k a ∈ interior (portChildTube T n v k) at hpre
    rw [ha] at hpre
    exact x.property.2 hpre
  let p : prototypeExterior (xor (T.sign n v k) true) := ⟨a,hn⟩
  have he : selectedHostExteriorPlacement T n v k p = x := Subtype.ext ha
  rw [← he]
  change selectedHostExteriorPlacement T n v k (filledChildShellPrototypeRead T n v k
    (selectedHostExteriorIntoFilled T n v k (selectedHostExteriorPlacement T n v k p))) = _
  rw [filledChildShellPrototypeRead_placement]

def multiChildShellIntoFilled : C(multiChildShell T n v,filledChildShell T n v k) :=
  ⟨fun p => ⟨p.val,multiChildShell_subset_filled T n v k p.property⟩,continuous_subtype_val.subtype_mk _⟩

/-- The exact selected port torus, with the positive/negative original gauge in all parameters. -/
def multiChildInnerMark : C(InnerBoundaryParameters,multiChildShell T n v) where
  toFun p := by
    let s := xor (T.sign n v k) true
    let q := actualInnerBoundary s p
    let x := selectedHostExteriorPlacement T n v k q
    have hchild : x.val ∈ portChildTube T n v k := by
      rw [portChildTube_eq_placement_image]
      exact ⟨q.val,⟨wholeInnerBoundaryParameter p,rfl⟩,rfl⟩
    exact ⟨x.val,interior_subset (portChildTube_subset_parent T n v k hchild),by
      intro hu
      obtain ⟨j,hj⟩ := mem_iUnion.mp hu
      by_cases he : j = k
      · subst j
        exact x.property.2 hj
      · exact disjoint_left.mp (portChildTube_disjoint T n v he) (interior_subset hj) hchild⟩
  continuous_toFun := (continuous_subtype_val.comp
    ((selectedHostExteriorPlacement T n v k).continuous.comp
      (actualInnerBoundary (xor (T.sign n v k) true)).continuous)).subtype_mk _

theorem multiChildInnerMark_read (p : InnerBoundaryParameters) :
    (multiChildInnerMark T n v k p).val =
      stdPath T (n+1) (portChild T n v k)
        (parameterGauge true (T.sign n v k) (wholeInnerBoundaryParameter p)) := by
  change selectedHostPlacement T n v k
    (signedTubeParam₀ (xor (T.sign n v k) true) (wholeInnerBoundaryParameter p)) = _
  rw [portChild_param_read,parameterGauge_involutive]

theorem multiChildInnerMark_range :
    range (fun p => (multiChildInnerMark T n v k p).val) = frontier (portChildTube T n v k) := by
  have hc : IsClosed (portChildTube T n v k) :=
    (isCompact_range (continuous_stdPath T (n+1) (portChild T n v k))).isClosed
  rw [frontier,hc.closure_eq]
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨⟨_,(multiChildInnerMark_read T n v k p).symm⟩,
      (multiChildShell_subset_filled T n v k (multiChildInnerMark T n v k p).property).2⟩
  · rintro ⟨hx,hnot⟩
    rw [portChildTube_eq_placement_image] at hx
    obtain ⟨p,⟨a,ha⟩,hp⟩ := hx
    have he : selectedHostPlacement T n v k (signedTubeParam₀ (xor (T.sign n v k) true) a) = x :=
      ha ▸ hp
    have hn : ‖(a.2 : ℂ)‖ = 2 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp a.2.property)
      apply le_of_not_gt
      intro hstrict
      have hi := signedTube_strict_mem_interior (xor (T.sign n v k) true) a hstrict
      rw [← selectedHostPlacement_preimage_child_interior T n v k] at hi
      change selectedHostPlacement T n v k
        (signedTubeParam₀ (xor (T.sign n v k) true) a) ∈ interior (portChildTube T n v k) at hi
      rw [he] at hi
      exact hnot hi
    let w : InnerBoundaryParameters := (a.1,⟨a.2.val,mem_sphere_zero_iff_norm.mpr hn⟩)
    exact ⟨w,he⟩

theorem multiChildInnerMark_prototype_factor :
    (filledChildShellPrototypeRead T n v k).comp
      ((multiChildShellIntoFilled T n v k).comp (multiChildInnerMark T n v k)) =
        actualInnerBoundary (xor (T.sign n v k) true) := by
  apply ContinuousMap.ext
  intro p
  exact filledChildShellPrototypeRead_placement T n v k (actualInnerBoundary (xor (T.sign n v k) true) p)

/-- On every original finite port, the exposed marked inner torus injects
on based fundamental groups, regardless of the other children. -/
theorem multiChildInnerMark_pi1_injective :
    Injective (FundamentalGroup.map (multiChildInnerMark T n v k) innerPeripheralBase) := by
  intro a b h
  apply actualInnerBoundary_pi1_injective (xor (T.sign n v k) true)
  rw [← multiChildInnerMark_prototype_factor T n v k]
  simp only [fundamentalGroup_map_comp_apply,h]

end Poincare4D.ActualFrontier
