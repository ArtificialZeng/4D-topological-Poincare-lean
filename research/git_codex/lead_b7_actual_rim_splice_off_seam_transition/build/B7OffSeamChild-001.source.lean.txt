import B7OffSeamNative

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
open scoped ContinuousMap
namespace Poincare4D.B7OffSeam

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower rootMark RootTorus)
open GlobalSelfPlumbing (Ambient normalRadius)
open Thm51Rows34 (castTorus)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SeamCompression
open B7Thinning B7BBranch B7Theorem42Actual
open B7RimGerm (graftPortSeam originalPortSeam)
open SSLeafCrossing (crossingSrc)
open SSRimCharts (rimSrc)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
  (a : PortIndex Q 0)

abbrev stripHeight := (oldAdjusted h41 G pin a).height

theorem unadjusted_eq (x : Stage (OldChild h41 G pin a) 2) :
    unadjusted h41 G pin a x =
      B7A.into Q a 2 (((theorem42ChildReembeddings h41 G pin).J a).into.into x) := rfl

private theorem adjusted_strip {B : StageBase Q 3} {s : SeamIndex Q 3}
    (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (theorem42Branches G pin a).tower 2)
    (ag : J.AgreesUpTo 1 (by decide) (by decide)) (lam : ℝ) (hp : 0 < lam) (hl : lam < 1)
    (x : Stage J.tree 2) {q : Ambient}
    (hq : q ∈ strip s.delta (adjustChild G pin C hs ha J ag lam hp hl).height)
    (he : B7A.into Q a 2 (J.into.into x) = C.Γ q) :
    (adjustChild G pin C hs ha J ag lam hp hl).map x =
      C.Γ (compressCoord (adjustChild G pin C hs ha J ag lam hp hl).height lam q) := by
  subst a
  let A := adjustChild G pin C hs rfl J ag lam hp hl
  let y := B7A.into Q (seamPort s) 2 (J.into.into x)
  have hb : y ∈ branchSet Q 2 (seamPort s) := by
    rw [← B7A.into_range]
    exact mem_range_self _
  have hr : y ∈ closedStripImage C A.height := ⟨q,hq,he.symm⟩
  change (pasted C A.height_pos A.height_lt hp hl hs ⟨y,hb⟩).val = _
  rw [pasted_on_strip _ _ _ _ _ _ _ hr]
  have hh : (⟨y,hr⟩ : closedStripImage C A.height) = ⟨C.Γ q,⟨q,hq,rfl⟩⟩ := Subtype.ext he
  rw [hh]
  exact compressionMap_apply C A.height_pos A.height_lt hp hl hq

private theorem adjusted_outside {B : StageBase Q 3} {s : SeamIndex Q 3}
    (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (theorem42Branches G pin a).tower 2)
    (ag : J.AgreesUpTo 1 (by decide) (by decide)) (lam : ℝ) (hp : 0 < lam) (hl : lam < 1)
    (x : Stage J.tree 2)
    (hx : B7A.into Q a 2 (J.into.into x) ∉
      collarBelow C (adjustChild G pin C hs ha J ag lam hp hl).height) :
    (adjustChild G pin C hs ha J ag lam hp hl).map x = B7A.into Q a 2 (J.into.into x) := by
  subst a
  let A := adjustChild G pin C hs rfl J ag lam hp hl
  change canonical C A.height_pos A.height_lt hp hl hs (J.into.into x) = _
  exact canonical_outside C A.height_pos A.height_lt hp hl hs _ hx

/-- The exact host coordinate formula with the actual protected height from the
old adjusted child's construction. It uses the unadjusted J coordinate lift. -/
theorem old_child_strip (x : Stage (OldChild h41 G pin a) 2) {q : Ambient}
    (hq : q ∈ strip (originalPortSeam Q 2 a).delta (stripHeight h41 G pin a))
    (he : unadjusted h41 G pin a x = (oldHost a).Γ q) :
    oldMap h41 G pin (B7GraftSource.into Q (ChildTree h41 G pin) a 2 x) =
      (oldHost a).Γ (compressCoord (stripHeight h41 G pin a) (half Q a) q) := by
  rw [(actualPlacement h41 G pin).readChild]
  exact adjusted_strip G pin a (oldHost a) rfl (seamPort_theorem42RootSeam Q a)
    _ _ _ _ _ x hq he

theorem old_child_outside (x : Stage (OldChild h41 G pin a) 2)
    (hx : unadjusted h41 G pin a x ∉ collarBelow (oldHost a) (stripHeight h41 G pin a)) :
    oldMap h41 G pin (B7GraftSource.into Q (ChildTree h41 G pin) a 2 x) =
      unadjusted h41 G pin a x := by
  rw [(actualPlacement h41 G pin).readChild]
  exact adjusted_outside G pin a (oldHost a) rfl (seamPort_theorem42RootSeam Q a) _ _ _ _ _ x hx

/-- Open room of the actual child before cutoff, defined by the original
unadjusted reembedding rather than by a relation to the graft coordinates. -/
def childRoom : Set (Stage (OldChild h41 G pin a) 2) :=
  unadjusted h41 G pin a ⁻¹' collarBelow (oldHost a) (stripHeight h41 G pin a)

theorem childRoom_open : IsOpen (childRoom h41 G pin a) :=
  (isOpen_collarBelow _ _).preimage (unadjusted h41 G pin a).continuous

omit h41 G pin in
private theorem hostAttach_childMark
    (t : FiniteKinkPorts.OuterTorus (FiniteBranchingPlumbingTower.childCount Q 0 a)) :
    hostAttach Q a t = (originalPortSeam Q 2 a).childMark t := by
  obtain ⟨k,rfl⟩ := rootPort_surjective Q a
  exact rootAttach_stage Q k t

theorem childRoom_contains_mark (p : RootTorus (OldChild h41 G pin a)) :
    rootMark (OldChild h41 G pin a) 2 p ∈ childRoom h41 G pin a := by
  let C := oldHost a
  let A := oldAdjusted h41 G pin a
  let J := (theorem42ChildReembeddings h41 G pin).J a
  let t := castTorus (markCount h41 G pin a) p
  have he : unadjusted h41 G pin a (rootMark (OldChild h41 G pin a) 2 p) =
      (originalPortSeam Q 2 a).childMark t := by
    exact (theorem42_branch_rootMark_eq J p).trans (hostAttach_childMark a t)
  obtain ⟨hm,-⟩ := compressionMap_childMark C A.height_pos A.height_lt
    (half_pos Q a) (half_lt_one Q a) t
  obtain ⟨q,hq,hq'⟩ := hm
  have hmod := strip_subset_seamModel C A.height_lt hq
  have hc : C.Γ q ∈ seamLocus Q 3 := by
    rw [hq']
    exact mem_iUnion.mpr ⟨originalPortSeam Q 2 a, t,rfl⟩
  change unadjusted h41 G pin a (rootMark (OldChild h41 G pin a) 2 p) ∈ collarBelow C A.height
  rw [he]
  refine ⟨q,⟨hmod,?_⟩,hq'⟩
  change q.1.im < A.height
  rw [(C.off_seams q hmod hc).1]
  exact A.height_pos

theorem childRoom_rep {x : Stage (OldChild h41 G pin a) 2} (hx : x ∈ childRoom h41 G pin a) :
    ∃ q : Ambient, q ∈ strictStrip (originalPortSeam Q 2 a).delta (stripHeight h41 G pin a) ∧
      unadjusted h41 G pin a x = (oldHost a).Γ q := by
  let C := oldHost a
  let A := oldAdjusted h41 G pin a
  have hb : unadjusted h41 G pin a x ∈ branchSet Q 2 a := by
    rw [unadjusted_eq,← B7A.into_range]
    exact mem_range_self _
  have hb' : unadjusted h41 G pin a x ∈ branchSet Q 2 (seamPort (originalPortSeam Q 2 a)) := by
    simpa only [show originalPortSeam Q 2 a = theorem42RootSeam Q a from rfl,
      seamPort_theorem42RootSeam] using hb
  have h : unadjusted h41 G pin a x ∈
      branchSet Q 2 (seamPort (originalPortSeam Q 2 a)) ∩ collarBelow C A.height := ⟨hb',hx⟩
  rw [branch_inter_collarBelow C rfl A.height_lt] at h
  obtain ⟨q,hq,hq'⟩ := h
  exact ⟨q,hq,hq'.symm⟩

theorem scale_lt_one_in_room {t : ℝ} (hlt : t < stripHeight h41 G pin a) :
    scale (stripHeight h41 G pin a) (half Q a) t < 1 := by
  have hh := (oldAdjusted h41 G pin a).height_pos
  have he : t / stripHeight h41 G pin a < 1 := (div_lt_iff₀ hh).2 (by simpa using hlt)
  rw [scale,mul_div_assoc]
  nlinarith [mul_pos (sub_pos.mpr (half_lt_one Q a)) (sub_pos.mpr he)]

/-- Separate phase, signed depth and radius reads in the actual host chart. -/
theorem childStrip_coordinates {q : Ambient} {τ : ℝ}
    (hq : q ∈ strictStrip (originalPortSeam Q 2 a).delta (stripHeight h41 G pin a))
    (hτ : q ∈ phaseWindow τ) :
    let k := scale (stripHeight h41 G pin a) (half Q a) q.1.im
    let z := compressCoord (stripHeight h41 G pin a) (half Q a) q
    z ∈ crossingSrc (oldHost a) τ ∧ z.1.re = q.1.re ∧ z.1.im = q.1.im ∧
      z.2 = k • q.2 ∧ ‖z.2‖ = k * ‖q.2‖ := by
  dsimp only
  let A := oldAdjusted h41 G pin a
  have hk := (scale_bounds A.height_pos (half_pos Q a) (half_lt_one Q a) hq.1 hq.2.1.le).1
  have hδ := (oldHost a).ε_pos.trans (oldHost a).ε_lt
  have hkn := scale_lt_one_in_room h41 G pin a hq.2.1
  have hnorm : ‖(compressCoord A.height (half Q a) q).2‖ =
      scale A.height (half Q a) q.1.im * ‖q.2‖ := by
    change ‖scale A.height (half Q a) q.1.im • q.2‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
  refine ⟨⟨?_,?_,hτ⟩,rfl,rfl,rfl,hnorm⟩
  · change |q.1.im| < (oldHost a).ε
    rw [abs_of_nonneg hq.1]
    exact hq.2.1.trans A.height_lt
  · rw [hnorm]
    exact (mul_le_mul_of_nonneg_left hq.2.2 hk.le).trans_lt ((by simpa only [one_mul] using mul_lt_mul_of_pos_right hkn hδ))

end Poincare4D.B7OffSeam
