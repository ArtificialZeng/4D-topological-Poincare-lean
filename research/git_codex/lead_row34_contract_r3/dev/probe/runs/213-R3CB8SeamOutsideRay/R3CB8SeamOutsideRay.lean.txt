import R3CB8RayOutsideLower
import R3CB7ReviewProbe

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 Thm51Rows34 SmoothStageLead
open SmoothStageLead.SeamCompression
open Thm51Rows34.R2 (AnnulusCircle BlockPin)
open Row4Design B7BBranch B7Theorem42Actual

private theorem blockIn_mem_preceding {Q : LevelTree} {d : ℕ}
    (hd : d ≤ 2) (v : FiniteBranchingPlumbingTower.Vertex Q d) (p : Block (Q.sign d v)) :
    blockIn Q 3 d (hd.trans (by decide)) v p ∈
      range (stageMap Q (show 2 ≤ 3 by decide)) :=
  ⟨blockIn Q 2 d hd v p,rfl⟩

private theorem rootStrip_in_preceding {Q : LevelTree} {B : StageBase Q 3} {s : SeamIndex Q 3}
    (C : SeamCollar B s) {h : ℝ} (hh : h < C.ε) (hs : s.d = 0) :
    closedStripImage C h ⊆ range (stageMap Q (show 2 ≤ 3 by decide)) := by
  rintro _ ⟨q,hq,rfl⟩
  have hm := strip_subset_seamModel C hh hq
  have hd : s.d + 1 ≤ 2 := by omega
  rcases lt_or_eq_of_le hq.1 with hp | hz
  · obtain ⟨o,_,ho⟩ := C.child q hm hp
    rw [ho]
    exact blockIn_mem_preceding hd _ _
  · obtain ⟨o,_,_,ho⟩ := C.seam q hm hz.symm hq.2.2
    rw [ho]
    exact blockIn_mem_preceding hd _ _

theorem terminalRay_outside_rootStrip {Q : LevelTree} {B : StageBase Q 3} {s : SeamIndex Q 3}
    (C : SeamCollar B s) {h : ℝ} (hh : h < C.ε) (hs : s.d = 0)
    (a : PortIndex Q 3) (z : AnnulusCircle Q a) (t : unitInterval) :
    shadowRay Q a (z,t) ∉ closedStripImage C h :=
  fun hstrip => shadowRay_outside_precedingStage Q a z t (rootStrip_in_preceding C hh hs hstrip)

/-- Exact equality of image membership at a point outside the depth-zero
strip, for the actual operation used to adjust the uncompressed child. -/
private theorem adjustChild_mem_off_rootStrip {Q : LevelTree}
    (G : GeometricTower Q 3) (pin : BlockPin G)
    {a : PortIndex Q 0} {B : StageBase Q 3} {s : SeamIndex Q 3}
    (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (theorem42Branches G pin a).tower 2)
    (agrees : J.AgreesUpTo 1 (by decide) (by decide))
    (lam : ℝ) (hp : 0 < lam) (hl : lam < 1)
    {x : Stage Q 3} (hx : x ∉ range (stageMap Q (show 2 ≤ 3 by decide))) :
    x ∈ range (adjustChild G pin C hs ha J agrees lam hp hl).map ↔
      x ∈ range ((theorem42Branches G pin a).reembeddingInto J) := by
  subst a
  let H := B7A.exists_strip_protects_branch_spines G pin C hs
  let h := H.choose
  let hh := H.choose_spec.choose
  let hhε := H.choose_spec.choose_spec.choose
  change x ∈ range (compressedReembedding C hh hhε hp hl hs J) ↔
    x ∈ range ((theorem42Branches G pin (seamPort s)).reembeddingInto J)
  have hOut : x ∉ closedStripImage C h := fun hmem =>
    hx (rootStrip_in_preceding C hhε hs hmem)
  let F := pasted C hh hhε hp hl hs
  constructor
  · rintro ⟨u,hu⟩
    let y := J.into.into u
    let Y : branchSet Q 2 (seamPort s) :=
      ⟨B7A.into Q (seamPort s) 2 y,by rw [← B7A.into_range]; exact mem_range_self y⟩
    have hEq : (F Y).val = x := hu
    let b := F Y
    have hb : b.val ∉ closedStripImage C h := hEq ▸ hOut
    have hfix : F b = b := pasted_off_strip C hh hhε hp hl hs b hb
    have hBy : Y = b :=
      (isEmbedding_pasted C hh hhε hp hl hs).injective hfix.symm
    exact ⟨u,(congrArg Subtype.val hBy).trans hEq⟩
  · rintro ⟨u,hu⟩
    have hy : B7A.into Q (seamPort s) 2 (J.into.into u) = x := hu
    have ho : B7A.into Q (seamPort s) 2 (J.into.into u) ∉ closedStripImage C h :=
      hy ▸ hOut
    exact ⟨u,(canonical_off_strip C hh hhε hp hl hs (J.into.into u) ho).trans hy⟩

/-- In the terminal block the selected compression has exactly the same
ray membership as its uncompressed Theorem 4.1 input. -/
theorem terminalRay_mem_pastedChild {Q : LevelTree} (h41 : theorem41Strong)
    (G : GeometricTower Q 3) (pin : BlockPin G) (b : PortIndex Q 0) (a : PortIndex Q 3)
    (z : AnnulusCircle Q a) (t : unitInterval) :
    shadowRay Q a (z,t) ∈ range (childMap h41 G pin (certifiedCollars Q) b) ↔
      shadowRay Q a (z,t) ∈ range ((theorem42Branches G pin b).reembeddingInto
        ((theorem42ChildReembeddings h41 G pin).J b)) := by
  let D := theorem42ChildReembeddings h41 G pin
  let K := certifiedCollars Q
  change _ ∈ range (adjustChild G pin (K.seam (theorem42RootSeam Q b)) rfl
    (seamPort_theorem42RootSeam Q b) (D.J b) (D.agrees b)
    (half Q b) (half_pos Q b) (half_lt_one Q b)).map ↔ _
  exact adjustChild_mem_off_rootStrip G pin (K.seam (theorem42RootSeam Q b))
    rfl (seamPort_theorem42RootSeam Q b) (D.J b) (D.agrees b)
    (half Q b) (half_pos Q b) (half_lt_one Q b) (shadowRay_outside_precedingStage Q a z t)

/-- The thinned root and the root seam compression change no membership
on these actual terminal rays. -/
theorem terminalRay_mem_actualGraft {Q : LevelTree} (h41 : theorem41Strong)
    (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 3)
    (z : AnnulusCircle Q a) (t : unitInterval) :
    shadowRay Q a (z,t) ∈ range (actualGraft h41 G pin).I.into ↔
      ∃ b : PortIndex Q 0, shadowRay Q a (z,t) ∈
        range ((theorem42Branches G pin b).reembeddingInto
          ((theorem42ChildReembeddings h41 G pin).J b)) := by
  let K := certifiedCollars Q
  let x := shadowRay Q a (z,t)
  change x ∈ range (actualPlacement h41 G pin).I.into ↔ _
  rw [(actualPlacement h41 G pin).whole_image]
  constructor
  · rintro (⟨p,hp⟩ | hchild)
    · have hm : rootMap G K p ∈ range (stageMap Q (show 2 ≤ 3 by decide)) :=
        blockIn_mem_preceding (d := 0) (by decide)
          (FiniteBranchingPlumbingTower.rootVertex Q) ((thinnedRoot G K).map p)
      have hx : x ∈ range (stageMap Q (show 2 ≤ 3 by decide)) := hp ▸ hm
      exact (shadowRay_outside_precedingStage Q a z t hx).elim
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hchild
      exact ⟨b,(terminalRay_mem_pastedChild h41 G pin b a z t).1 hb⟩
  · rintro ⟨b,hb⟩
    exact Or.inr (mem_iUnion.mpr ⟨b,(terminalRay_mem_pastedChild h41 G pin b a z t).2 hb⟩)

end Poincare4D.Row34R31
