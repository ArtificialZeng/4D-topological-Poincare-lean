import ActualFirstSuccessorComposite
import ActualUpperParentExit

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Metric Topology ContinuousMap unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Ambient)
open PlacementContractR3 (Stage blockIn physicalBoundary)
open SmoothStageLead SSLeafCrossing
open ActualExplicitSeam (collar)
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteChildrenCollarAbsorption (outerMap absorption productCollar)
open FiniteChildCollarAbsorption (inwardTime)
open FiniteChildOuterCollar (collarOutside collarBase)
open FiniteKinkPlumbing (outsideInclusion)

variable (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1)

local notation "s" => firstSeam T v w
local notation "C₀" => collar s
abbrev FirstSpineCrossingSource := crossingSrc (collar (firstSeam T v w)) 0

/-- The entire central crossing chart is in the selected original branch.
The negative and positive halves are read in their respective native blocks. -/
theorem firstSpineCrossing_mem_branch {q : Ambient} (hq : q ∈ FirstSpineCrossingSource T v w) :
    (C₀).Γ q ∈ branchSet T v 1 := by
  have hm := (crossingSrc_model C₀ 0 hq).1
  by_cases h : q.1.im ≤ 0
  · obtain ⟨p,hp⟩ := (C₀).parent q hm h
    rw [← hp]
    have he : (s).parent = v := w.property
    change blockIn T 7 6 (by decide) (s).parent p ∈ branchSet T v 1
    have hg (u : Vertex T 6) (hu : u = v) (b : FiniteKinkPlumbing.Space (T.sign 6 u)) :
        blockIn T 7 6 (by decide) u b ∈ branchSet T v 1 := by
      subst u
      exact blockIn_mem_branch T v (Nat.zero_le 1) ⟨v,rfl⟩ b
    exact hg _ he p
  · obtain ⟨p,_,hp⟩ := (C₀).child q hm (lt_of_not_ge h)
    rw [hp]
    exact blockIn_mem_branch T v (le_refl 1) w _

def firstSpineCrossing : C(FirstSpineCrossingSource T v w,Branch T v 1) :=
  ⟨fun q => ⟨(C₀).Γ q,firstSpineCrossing_mem_branch T v w q.property⟩,
    (crossingPatch C₀ 0).emb.continuous.subtype_mk _⟩

theorem firstSpineCrossing_isOpenEmbedding :
    IsOpenEmbedding (firstSpineCrossing T v w) := by
  let P := crossingPatch C₀ 0
  refine ⟨IsEmbedding.of_comp (firstSpineCrossing T v w).continuous continuous_subtype_val P.emb.isEmbedding,?_⟩
  have e : range (firstSpineCrossing T v w) = Subtype.val ⁻¹' range P.map := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q,rfl⟩
    · rintro ⟨q,hq⟩
      exact ⟨q,Subtype.ext hq⟩
  rw [e]
  exact P.emb.isOpen_range.preimage continuous_subtype_val

theorem firstSpineCrossing_avoids_boundary (q : FirstSpineCrossingSource T v w) :
    (firstSpineCrossing T v w q).val ∉ physicalBoundary T 7 := by
  intro h
  have hb := ((C₀).boundary q (crossingSrc_model C₀ 0 q.property).1).mp h
  rcases hb with h | h
  · exact (not_le_of_gt q.property.2.1) h.2
  · exact q.property.2.1.ne h.2

theorem firstParentArc_in_crossing (t : I) :
    firstParentArcInBranch T v w t =
      firstSpineCrossing T v w ⟨firstEntryCoord T v w (firstEntryTime T v w t),
        firstEntryCoord_mem T v w (firstEntryTime T v w t)⟩ := by
  apply Subtype.ext
  rw [firstParentArcInBranch_stage,firstEntryStage_read]
  rfl

/-- Positive seam depth in the physical (already absorbed) child collar. -/
def firstSpineChildDepth (t : I) : ℝ := (inwardTime t : ℝ)

def firstSpineChildCoord (t : I) : Ambient := (Complex.ofReal (firstSpineChildDepth t) * Complex.I,0)

theorem firstSpineChildCoord_mem (t : I) (ht : firstSpineChildDepth t < (C₀).ε) :
    firstSpineChildCoord t ∈ FirstSpineCrossingSource T v w := by
  have hd : 0 ≤ firstSpineChildDepth t := (inwardTime t).property.1
  have hδ := (C₀).ε_pos.trans (C₀).ε_lt
  change |(Complex.ofReal (firstSpineChildDepth t) * Complex.I).im| < (C₀).ε ∧
    ‖(0:ℂ)‖ < (s).delta ∧ |(Complex.ofReal (firstSpineChildDepth t) * Complex.I).re - 0| < 1/4
  simpa [abs_of_nonneg hd] using And.intro ht (And.intro hδ (by norm_num : (0:ℝ) < 1/4))

private theorem collarBase_axis (n : ℕ) (u : I) :
    collarBase (axisMark n).1 u = ((FiniteKinkPorts.outerRadius n - (u : ℝ) : ℝ) : ℂ) := by
  change (1 - (u:ℝ)/FiniteKinkPorts.outerRadius n) •
    ((FiniteKinkPorts.outerRadius n : ℝ):ℂ) = _
  rw [Complex.real_smul, ← Complex.ofReal_mul, sub_mul,one_mul,
    div_mul_cancel₀ _ (FiniteKinkPorts.outerRadius_pos n).ne']

private theorem firstCollarArc_physical (t : I) :
    (firstCollarArc T v w t).val =
      blockIn T 7 7 le_rfl w.val
        (FiniteChildOuterCollar.collar (FirstSign T v w) (axisMark (FirstCount T v w),inwardTime t)) := by
  let a : FirstTrace T v := ⟨w,axisMark (FirstCount T v w)⟩
  change (firstSpanHomeomorph T v (cell (outerMap (FirstSign T v)) (firstParentMark T v)
    (mappingCylinderProduct (outerMap (FirstSign T v)) (a,t)))).val = _
  rw [firstSpanHomeomorph_cell,FiniteChildrenCollarAbsorption.absorption_product]
  rfl

/-- Literal read on the child side of the very same chart as the parent
entry. The depth is the original collar time, with its direction retained. -/
theorem firstCollarArc_in_crossing (t : I) (ht : firstSpineChildDepth t < (C₀).ε) :
    firstCollarArc T v w t =
      firstSpineCrossing T v w ⟨firstSpineChildCoord t,firstSpineChildCoord_mem T v w t ht⟩ := by
  apply Subtype.ext
  by_cases h : firstSpineChildDepth t = 0
  · have h1 : t = 1 := by
      apply Subtype.ext
      change (1/4:ℝ)*(1-(t:ℝ)) = 0 at h
      change (t:ℝ) = 1
      linarith
    subst t
    have hq : firstSpineChildCoord (1:I) = firstEntryCoord T v w 0 := by
      apply Prod.ext
      · apply Complex.ext <;> simp [firstSpineChildCoord,firstSpineChildDepth,inwardTime,firstEntryCoord]
      · rfl
    change (firstCollarArc T v w (1:I)).val = (C₀).Γ (firstSpineChildCoord (1:I))
    rw [hq]
    exact (firstEntryStage_zero T v w).symm.trans (firstEntryStage_read T v w 0)
  · have hd : 0 < firstSpineChildDepth t :=
      lt_of_le_of_ne (inwardTime t).property.1 (Ne.symm h)
    have hp : 0 < (firstSpineChildCoord t).1.im := by simpa [firstSpineChildCoord] using hd
    obtain ⟨p,he,hp'⟩ := (C₀).child (firstSpineChildCoord t)
      ((crossingSrc_model C₀ 0 (firstSpineChildCoord_mem T v w t ht)).1) hp
    have hcoords :
        ((p.1:ℂ),(p.2:ℂ)) =
          (((FiniteKinkPorts.outerRadius (FirstCount T v w) - firstSpineChildDepth t:ℝ):ℂ),0) := by
      rw [he]
      simp [SmoothStageLead.childCoord,firstSpineChildCoord,SmoothStageLead.eArg]
      rfl
    have hp'' : p = collarOutside (FirstCount T v w) (axisMark (FirstCount T v w),inwardTime t) := by
      apply Prod.ext
      · apply Subtype.ext
        exact (congrArg Prod.fst hcoords).trans (collarBase_axis _ _).symm
      · apply Subtype.ext
        exact congrArg Prod.snd hcoords
    change (firstCollarArc T v w t).val = (C₀).Γ (firstSpineChildCoord t)
    rw [firstCollarArc_physical,hp',hp'']
    rfl

end Poincare4D.ActualMitosis
