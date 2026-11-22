import H2KProfileChoice
import H2KCutModels
import H2KSlitGerms

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

def markCutInward (sgn : Bool) (p : ℝ × ℝ) : ℝ :=
  if sgn then p.1 else -p.1

def markQuadrant (sgn : Bool) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ 0 ≤ markCutInward sgn p}

def markChamfer (r : ℝ) (sgn : Bool) : Set (ℝ × ℝ) :=
  {p | 0 ≤ chamfer r (markCutInward sgn p,p.2)}

def markBevel (r : ℝ) (sgn : Bool) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ 0 ≤ markCutInward sgn p ∧ r ≤ p.2 + markCutInward sgn p}

def markSlit {r : ℝ} (hr : 0 < r) (sgn : Bool) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 + smoothFall hr p.1 ∧ 0 ≤ markCutInward sgn p}

private theorem conjProfile_mem_image {r : ℝ} (F : PlaneProfile r)
    (E : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hE : ∀ p : ℝ × ℝ,
      8*r ≤ |p.1| ∨ 8*r ≤ |p.2| → 8*r ≤ |(E p).1| ∨ 8*r ≤ |(E p).2|)
    (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    p ∈ (fun q => (conjProfile F E hE).change (1,q)) '' S ↔
      E p ∈ (fun q => F.change (1,q)) '' (E '' S) := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨E q,mem_image_of_mem E hq,?_⟩
    change F.change (1,E q) = E (E.symm (F.change (1,E q)))
    exact (E.apply_symm_apply _).symm
  · rintro ⟨_,⟨q,hq,rfl⟩,h⟩
    refine ⟨q,hq,?_⟩
    change E.symm (F.change (1,E q)) = p
    change F.change (1,E q) = E p at h
    rw [h,E.symm_apply_apply]

private theorem swap_markQuadrant (s : Bool) :
    swapPlane '' markQuadrant s = sharedHalf s := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    cases s <;> simpa [swapPlane,markQuadrant,markCutInward,sharedHalf] using hq
  · intro hp
    refine ⟨(p.2,p.1),?_,rfl⟩
    cases s <;> simpa [swapPlane,markQuadrant,markCutInward,sharedHalf] using hp

private theorem flip_markQuadrant :
    flipCut '' markQuadrant false = {p | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨hq.2,hq.1⟩
  · intro hp
    exact ⟨(-p.1,p.2),⟨hp.2,by simpa [markCutInward] using hp.1⟩,
      Prod.ext (neg_neg _) rfl⟩

theorem mark_diagonal_pos {r : ℝ} (hr : 0 < r) :
    (fun p => (diagonalProfile hr).change (1,p)) '' markQuadrant true =
      markChamfer r true := by
  have h : markQuadrant true = {p | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
    ext p
    exact and_comm
  rw [h]
  exact diagonalChamferPush_image r

theorem mark_diagonal_neg {r : ℝ} (hr : 0 < r) :
    (fun p => (flipProfile (diagonalProfile hr)).change (1,p)) '' markQuadrant false =
      markChamfer r false := by
  ext p
  change p ∈ (fun q => (conjProfile (diagonalProfile hr) flipCut _).change (1,q)) '' _ ↔ _
  rw [conjProfile_mem_image,flip_markQuadrant]
  change flipCut p ∈ (fun q => diagonalChamferPush r (1,q)) '' _ ↔ _
  rw [diagonalChamferPush_image]
  rfl

theorem mark_swapped_slit {r : ℝ} (hr : 0 < r) (s : Bool) :
    (fun p => (swapProfile (supportedSlitProfile hr)).change (1,p)) '' markQuadrant s =
      markSlit hr s := by
  ext p
  change p ∈ (fun q => (conjProfile (supportedSlitProfile hr) swapPlane _).change (1,q)) '' _ ↔ _
  refine (conjProfile_mem_image _ swapPlane _ _ p).trans ?_
  rw [swap_markQuadrant]
  change swapPlane p ∈ (fun q => smoothSlitPush hr (1,q)) '' _ ↔ _
  rw [smoothSlit_images]
  change (-smoothFall hr p.1 ≤ p.2 ∧ (if s then 0 ≤ p.1 else p.1 ≤ 0)) ↔ _
  cases s
  · change (-smoothFall hr p.1 ≤ p.2 ∧ p.1 ≤ 0) ↔
      (0 ≤ p.2 + smoothFall hr p.1 ∧ 0 ≤ -p.1)
    rw [neg_nonneg]
    exact and_congr_left (fun _ => by constructor <;> intro h <;> linarith)
  · change (-smoothFall hr p.1 ≤ p.2 ∧ 0 ≤ p.1) ↔
      (0 ≤ p.2 + smoothFall hr p.1 ∧ 0 ≤ p.1)
    exact and_congr_left (fun _ => by constructor <;> intro h <;> linarith)

theorem mark_swapped_bevel {r : ℝ} (hr : 0 < r) (s : Bool) :
    (fun p => (swapProfile (bevelProfile hr)).change (1,p)) '' markQuadrant s =
      markBevel r s := by
  ext p
  change p ∈ (fun q => (conjProfile (bevelProfile hr) swapPlane _).change (1,q)) '' _ ↔ _
  refine (conjProfile_mem_image _ swapPlane _ _ p).trans ?_
  rw [swap_markQuadrant]
  change swapPlane p ∈ (fun q => pairedBevel r (1,q)) '' _ ↔ _
  rw [pairedBevel_image hr]
  change (bevelRise r p.1 ≤ p.2 ∧ (if s then 0 ≤ p.1 else p.1 ≤ 0)) ↔ _
  cases s
  · change (bevelRise r p.1 ≤ p.2 ∧ p.1 ≤ 0) ↔
      (0 ≤ p.2 ∧ 0 ≤ -p.1 ∧ r ≤ p.2 + -p.1)
    constructor
    · rintro ⟨hg,hf⟩
      rw [bevelRise,abs_of_nonpos hf,max_le_iff] at hg
      exact ⟨hg.1,neg_nonneg.2 hf,by linarith [hg.2]⟩
    · rintro ⟨hg,hf,hs⟩
      have hf' := neg_nonneg.1 hf
      refine ⟨?_,hf'⟩
      rw [bevelRise,abs_of_nonpos hf',max_le_iff]
      exact ⟨hg,by linarith⟩
  · exact bevelHalf_pos_inequalities r (p.2,p.1)

end Poincare4D.H2K
